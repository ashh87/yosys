/*
 *  yosys -- Yosys Open SYnthesis Suite
 *
 *  Copyright (C) 2012  Claire Xenia Wolf <claire@yosyshq.com>
 *
 *  Permission to use, copy, modify, and/or distribute this software for any
 *  purpose with or without fee is hereby granted, provided that the above
 *  copyright notice and this permission notice appear in all copies.
 *
 *  THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES
 *  WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF
 *  MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR
 *  ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES
 *  WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN
 *  ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF
 *  OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
 *
 */

#include "kernel/yosys.h"
#include "kernel/macc.h"

USING_YOSYS_NAMESPACE
PRIVATE_NAMESPACE_BEGIN

struct MaccmapWorker
{
	std::vector<std::set<RTLIL::SigBit>> bits;
	RTLIL::Module *module;
	int width;

	MaccmapWorker(RTLIL::Module *module, int width) : module(module), width(width)
	{
		bits.resize(width);
	}

	void add(RTLIL::SigBit bit, int position)
	{
		if (position >= width || bit == State::S0)
			return;

		if (bits.at(position).count(bit)) {
			bits.at(position).erase(bit);
			add(bit, position+1);
		} else {
			bits.at(position).insert(bit);
		}
	}

	dict<RTLIL::SigBit, RTLIL::SigBit> inverted;

	// One inverter per bit, shared by every term that inverts it, so that
	// copies of an inverted bit in one column still pair up in add().
	RTLIL::SigBit invert(RTLIL::SigBit bit)
	{
		if (!bit.wire)
			return bit == State::S0 ? State::S1 : bit == State::S1 ? State::S0 : bit;
		auto it = inverted.find(bit);
		if (it != inverted.end())
			return it->second;
		return inverted[bit] = module->Not(NEW_ID, RTLIL::SigSpec(bit))[0];
	}

	void add(RTLIL::SigSpec a, bool is_signed, bool do_subtract)
	{
		// An operand whose top bits are copies of one bit (a sign extension
		// written out, e.g. {{9{x[15]}}, x}) is that bit's signed value.
		if (!is_signed) {
			int n = GetSize(a);
			while (n > 1 && a[n-1].wire && a[n-1] == a[n-2])
				n--;
			if (n < GetSize(a) && n < width) {
				a = a.extract(0, n);
				is_signed = true;
			}
		}

		// Sign-extension elimination: a signed n-bit v narrower than the sum
		// is (v with its sign bit inverted, unsigned) - 2^(n-1). The term
		// then adds one bit per column up to n-1 instead of copies of its
		// sign bit in every column above, and the constants of all terms
		// fold into one through add(). Subtracted: -v = ~v + 1, where ~v is
		// the sign extension of the n-bit ~v.
		int n = GetSize(a);
		if (is_signed && n > 1 && n < width && a[n-1].wire)
		{
			if (do_subtract) {
				RTLIL::SigSpec inv;
				for (auto bit : a)
					inv.append(invert(bit));
				a = inv;
				add(State::S1, 0);
			}
			for (int i = 0; i < n-1; i++)
				add(a[i], i);
			add(invert(a[n-1]), n-1);
			for (int i = n-1; i < width; i++)
				add(State::S1, i);
			return;
		}

		a.extend_u0(width, is_signed);

		if (do_subtract) {
			a = module->Not(NEW_ID, a);
			add(State::S1, 0);
		}

		for (int i = 0; i < width; i++)
			add(a[i], i);
	}

	void add(RTLIL::SigSpec a, RTLIL::SigSpec b, bool is_signed, bool do_subtract)
	{
		if (GetSize(a) < GetSize(b))
			std::swap(a, b);

		a.extend_u0(width, is_signed);

		if (GetSize(b) > width)
			b.extend_u0(width, is_signed);

		for (int i = 0; i < GetSize(b); i++)
			if (is_signed && i+1 == GetSize(b))
			{
				a = {module->Not(NEW_ID, a.extract(i, width-i)), RTLIL::SigSpec(0, i)};
				add(module->And(NEW_ID, a, RTLIL::SigSpec(b[i], width)), false, do_subtract);
				add({b[i], RTLIL::SigSpec(0, i)}, false, do_subtract);
			}
			else
			{
				add(module->And(NEW_ID, a, RTLIL::SigSpec(b[i], width)), false, do_subtract);
				a = {a.extract(0, width-1), State::S0};
			}
	}

	void fulladd(RTLIL::SigSpec &in1, RTLIL::SigSpec &in2, RTLIL::SigSpec &in3, RTLIL::SigSpec &out1, RTLIL::SigSpec &out2)
	{
		int start_index = 0, stop_index = GetSize(in1);

		while (start_index < stop_index && in1[start_index] == State::S0 && in2[start_index] == RTLIL::S0 && in3[start_index] == RTLIL::S0)
			start_index++;

		while (start_index < stop_index && in1[stop_index-1] == State::S0 && in2[stop_index-1] == RTLIL::S0 && in3[stop_index-1] == RTLIL::S0)
			stop_index--;

		if (start_index == stop_index)
		{
			out1 = RTLIL::SigSpec(0, GetSize(in1));
			out2 = RTLIL::SigSpec(0, GetSize(in1));
		}
		else
		{
			RTLIL::SigSpec out_zeros_lsb(0, start_index), out_zeros_msb(0, GetSize(in1)-stop_index);

			in1 = in1.extract(start_index, stop_index-start_index);
			in2 = in2.extract(start_index, stop_index-start_index);
			in3 = in3.extract(start_index, stop_index-start_index);

			int width = GetSize(in1);
			RTLIL::Wire *w1 = module->addWire(NEW_ID, width);
			RTLIL::Wire *w2 = module->addWire(NEW_ID, width);

			RTLIL::Cell *cell = module->addCell(NEW_ID, ID($fa));
			cell->setParam(ID::WIDTH, width);
			cell->setPort(ID::A, in1);
			cell->setPort(ID::B, in2);
			cell->setPort(ID::C, in3);
			cell->setPort(ID::Y, w1);
			cell->setPort(ID::X, w2);

			out1 = {out_zeros_msb, w1, out_zeros_lsb};
			out2 = {out_zeros_msb, w2, out_zeros_lsb};
		}
	}

	int tree_bit_slots(int n)
	{
	#if 0
		int retval = 1;
		while (n > 2) {
			retval += n / 3;
			n = 2*(n / 3) + (n % 3);
		}
		return retval;
	#else
		return max(n - 1, 0);
	#endif
	}

	RTLIL::SigSpec synth()
	{
		std::vector<RTLIL::SigSpec> summands;
		std::vector<RTLIL::SigBit> tree_sum_bits;
		int unique_tree_bits = 0;
		int count_tree_words = 0;

		while (1)
		{
			RTLIL::SigSpec summand(0, width);
			bool got_data_bits = false;

			for (int i = 0; i < width; i++)
				if (!bits.at(i).empty()) {
					auto it = bits.at(i).begin();
					summand[i] = *it;
					bits.at(i).erase(it);
					got_data_bits = true;
				}

			if (!got_data_bits)
				break;

			summands.push_back(summand);

			while (1)
			{
				int free_bit_slots = tree_bit_slots(GetSize(summands)) - GetSize(tree_sum_bits);

				int max_depth = 0, max_position = 0;
				for (int i = 0; i < width; i++)
					if (max_depth <= GetSize(bits.at(i))) {
						max_depth = GetSize(bits.at(i));
						max_position = i;
					}

				if (max_depth == 0 || max_position > 4)
					break;

				int required_bits = 0;
				for (int i = 0; i <= max_position; i++)
					if (GetSize(bits.at(i)) == max_depth)
						required_bits += 1 << i;

				if (required_bits > free_bit_slots)
					break;

				for (int i = 0; i <= max_position; i++)
					if (GetSize(bits.at(i)) == max_depth) {
						auto it = bits.at(i).begin();
						RTLIL::SigBit bit = *it;
						for (int k = 0; k < (1 << i); k++, free_bit_slots--)
							tree_sum_bits.push_back(bit);
						bits.at(i).erase(it);
						unique_tree_bits++;
					}

				count_tree_words++;
			}
		}

		if (!tree_sum_bits.empty())
			log("  packed %d (%d) bits / %d words into adder tree\n", GetSize(tree_sum_bits), unique_tree_bits, count_tree_words);

		if (GetSize(summands) == 0) {
			log_assert(tree_sum_bits.empty());
			return RTLIL::SigSpec(0, width);
		}

		if (GetSize(summands) == 1) {
			log_assert(tree_sum_bits.empty());
			return summands.front();
		}

		while (GetSize(summands) > 2)
		{
			std::vector<RTLIL::SigSpec> new_summands;
			for (int i = 0; i < GetSize(summands); i += 3)
				if (i+2 < GetSize(summands)) {
					RTLIL::SigSpec in1 = summands[i];
					RTLIL::SigSpec in2 = summands[i+1];
					RTLIL::SigSpec in3 = summands[i+2];
					RTLIL::SigSpec out1, out2;
					fulladd(in1, in2, in3, out1, out2);
					RTLIL::SigBit extra_bit = State::S0;
					if (!tree_sum_bits.empty()) {
						extra_bit = tree_sum_bits.back();
						tree_sum_bits.pop_back();
					}
					new_summands.push_back(out1);
					new_summands.push_back({out2.extract(0, width-1), extra_bit});
				} else {
					new_summands.push_back(summands[i]);
					i -= 2;
				}
			summands.swap(new_summands);
		}


		RTLIL::Cell *c = module->addCell(NEW_ID, ID($alu));
		c->setPort(ID::A, summands.front());
		c->setPort(ID::B, summands.back());
		c->setPort(ID::CI, State::S0);
		c->setPort(ID::BI, State::S0);
		c->setPort(ID::Y, module->addWire(NEW_ID, width));
		c->setPort(ID::X, module->addWire(NEW_ID, width));
		c->setPort(ID::CO, module->addWire(NEW_ID, width));
		c->fixup_parameters();

		if (!tree_sum_bits.empty()) {
			c->setPort(ID::CI, tree_sum_bits.back());
			tree_sum_bits.pop_back();
		}
		log_assert(tree_sum_bits.empty());

		return c->getPort(ID::Y);
	}
};

// A sum as a balanced tree of $add and $sub cells, each as wide as its value
// needs, for chips whose carry chains add at the cost of one lookup table a
// bit: a full adder of the default mapping takes two.
struct MaccTree
{
	struct Term {
		RTLIL::SigSpec sig; // times 2**low
		int low;
		bool do_subtract, is_signed;
		int level, order;
	};

	RTLIL::Module *module;
	int width;
	std::string src;
	std::vector<Term> terms;
	RTLIL::Const constant;
	int count = 0;

	MaccTree(RTLIL::Module *module, int width, std::string src) :
			module(module), width(width), src(src), constant(0, width) { }

	void add(RTLIL::SigSpec sig, int low, bool do_subtract, bool is_signed, int level)
	{
		// the bits of the sum only
		if (low >= width || GetSize(sig) == 0)
			return;
		if (GetSize(sig) > width - low) {
			sig = sig.extract(0, width - low);
			is_signed = false;
		}

		// a sign repeated at the top is a narrower signed number; so is one
		// that reaches the top of the sum
		int size = GetSize(sig);
		if (is_signed || low + size == width) {
			while (size > 1 && sig[size-2] == sig[size-1])
				size--;
			if (size < GetSize(sig))
				is_signed = true;
		}
		if (!is_signed || sig[size-1] == State::S0) {
			is_signed = false;
			while (size > 0 && sig[size-1] == State::S0)
				size--;
		}

		int zeros = 0;
		while (zeros < size && sig[zeros] == State::S0)
			zeros++;
		if (zeros == size)
			return;
		sig = sig.extract(zeros, size - zeros);
		low += zeros;

		if (sig.is_fully_const()) {
			RTLIL::SigSpec whole(State::S0, low);
			whole.append(sig);
			constant = do_subtract ?
					RTLIL::const_sub(constant, whole.as_const(), is_signed, is_signed, width) :
					RTLIL::const_add(constant, whole.as_const(), is_signed, is_signed, width);
			return;
		}
		terms.push_back({sig, low, do_subtract, is_signed, level, count++});
	}

	// A product with a constant: its signed digits, no two of them neighbours.
	void add_scaled(RTLIL::SigSpec sig, RTLIL::Const by, bool do_subtract, bool is_signed)
	{
		std::vector<bool> bits;
		for (int i = 0; i < width + 1; i++)
			bits.push_back(i < GetSize(by) ? by[i] == State::S1 :
					is_signed && GetSize(by) && by[GetSize(by)-1] == State::S1);
		bool carry = false;
		for (int i = 0; i < width; i++) {
			int digit = bits[i] + carry;
			carry = digit == 2 || (digit == 1 && bits[i+1]);
			if (digit == 1)
				add(sig, i, do_subtract != carry, is_signed, 0);
		}
	}

	void merge(Term a, Term b)
	{
		bool subtract = a.do_subtract != b.do_subtract;
		bool negate = !subtract && a.do_subtract;
		if (subtract ? a.do_subtract : a.low > b.low)
			std::swap(a, b);
		int low = std::min(a.low, b.low);
		int level = std::max(a.level, b.level) + 1;

		// the bits of a below b's are the sum's own
		RTLIL::SigSpec below;
		if (a.low < b.low) {
			int n = b.low - a.low;
			if (GetSize(a.sig) <= n)
				a.sig.extend_u0(a.is_signed ? n + 1 : n, a.is_signed);
			below = a.sig.extract(0, n);
			a.sig = a.sig.extract(n, GetSize(a.sig) - n);
			if (GetSize(a.sig) == 0 && !subtract) {
				below.append(b.sig);
				add(below, low, negate, b.is_signed, level - 1);
				return;
			}
			if (GetSize(a.sig) == 0)
				a.sig = State::S0;
		} else if (a.low > b.low) {
			RTLIL::SigSpec zeros(State::S0, a.low - b.low);
			zeros.append(a.sig);
			a.sig = zeros;
		}

		bool is_signed = a.is_signed || b.is_signed || subtract;
		if (is_signed && !a.is_signed)
			a.sig.append(State::S0);
		if (is_signed && !b.is_signed)
			b.sig.append(State::S0);
		int size = std::min(width - b.low, std::max(GetSize(a.sig), GetSize(b.sig)) + 1);
		RTLIL::Wire *y = module->addWire(NEW_ID, size);
		RTLIL::Cell *cell = subtract ?
				module->addSub(NEW_ID, a.sig, b.sig, y, is_signed) :
				module->addAdd(NEW_ID, a.sig, b.sig, y, is_signed);
		cell->set_src_attribute(src);
		below.append(y);
		add(below, low, negate, is_signed, level);
	}

	// Two terms without a bit in common are one, no adder: the partial products
	// p0 and p3 << 36 of a wide multiplication. The lower one is unsigned, and
	// of those above it the nearest is taken.
	void join()
	{
		for (int i = 0; i < GetSize(terms); i++) {
			if (terms[i].is_signed)
				continue;
			int top = terms[i].low + GetSize(terms[i].sig), best = -1;
			for (int j = 0; j < GetSize(terms); j++)
				if (j != i && terms[j].low >= top && terms[j].do_subtract == terms[i].do_subtract &&
						terms[j].level == terms[i].level && (best < 0 || terms[j].low < terms[best].low))
					best = j;
			if (best < 0)
				continue;
			terms[i].sig.append(RTLIL::SigSpec(State::S0, terms[best].low - top));
			terms[i].sig.append(terms[best].sig);
			terms[i].is_signed = terms[best].is_signed;
			terms.erase(terms.begin() + best);
			i = -1; // (what has grown may take another)
		}
	}

	RTLIL::SigSpec synth()
	{
		RTLIL::Const rest = constant;
		constant = RTLIL::Const(0, width);
		if (rest.as_bool()) {
			// (as a term: add() would only set it aside again)
			int low = 0;
			while (rest[low] != State::S1)
				low++;
			int size = width - low;
			while (size > 1 && rest[low+size-2] == rest[low+size-1])
				size--;
			bool is_signed = rest[low+size-1] == State::S1 && low + size < width;
			terms.push_back({RTLIL::SigSpec(rest).extract(low, size), low, false, is_signed, 0, count++});
		}
		join();
		// the two that are known first, of those the two that start lowest
		while (GetSize(terms) > 1) {
			std::sort(terms.begin(), terms.end(), [](const Term &a, const Term &b) {
				return std::tie(a.level, a.low, a.order) < std::tie(b.level, b.low, b.order);
			});
			Term a = terms[0], b = terms[1];
			terms.erase(terms.begin(), terms.begin() + 2);
			merge(a, b);
		}
		if (terms.empty())
			return RTLIL::SigSpec(State::S0, width);
		RTLIL::SigSpec y(State::S0, terms[0].low);
		y.append(terms[0].sig);
		y.extend_u0(width, terms[0].is_signed);
		if (terms[0].do_subtract)
			y = module->Neg(NEW_ID, y, true, src);
		return y;
	}
};

PRIVATE_NAMESPACE_END
YOSYS_NAMESPACE_BEGIN

extern void maccmap(RTLIL::Module *module, RTLIL::Cell *cell, bool unmap = false, bool tree = false);

void maccmap(RTLIL::Module *module, RTLIL::Cell *cell, bool unmap, bool tree)
{
	int width = GetSize(cell->getPort(ID::Y));

	Macc macc;
	macc.from_cell(cell);

	RTLIL::SigSpec all_input_bits;
	all_input_bits.append(cell->getPort(ID::A));
	all_input_bits.append(cell->getPort(ID::B));

	if (all_input_bits.to_sigbit_set().count(RTLIL::Sx)) {
		module->connect(cell->getPort(ID::Y), RTLIL::SigSpec(RTLIL::Sx, width));
		return;
	}

	for (auto &term : macc.terms)
		if (GetSize(term.in_b) == 0)
			log("  %s %s (%d bits, %s)\n", term.do_subtract ? "sub" : "add", log_signal(term.in_a),
					GetSize(term.in_a), term.is_signed ? "signed" : "unsigned");
		else
			log("  %s %s * %s (%dx%d bits, %s)\n", term.do_subtract ? "sub" : "add", log_signal(term.in_a), log_signal(term.in_b),
					GetSize(term.in_a), GetSize(term.in_b), term.is_signed ? "signed" : "unsigned");

	if (tree)
	{
		MaccTree worker(module, width, cell->get_src_attribute());
		for (auto &term : macc.terms) {
			RTLIL::SigSpec a = term.in_a, b = term.in_b;
			if (a.is_fully_const())
				std::swap(a, b);
			if (GetSize(term.in_b) == 0) {
				worker.add(term.in_a, 0, term.do_subtract, term.is_signed, 0);
			} else if (b.is_fully_def()) {
				worker.add_scaled(a, b.as_const(), term.do_subtract, term.is_signed);
			} else {
				RTLIL::Wire *y = module->addWire(NEW_ID, std::min(width, GetSize(a) + GetSize(b)));
				module->addMul(NEW_ID, a, b, y, term.is_signed)->set_src_attribute(cell->get_src_attribute());
				worker.add(y, 0, term.do_subtract, term.is_signed, 1);
			}
		}
		module->connect(cell->getPort(ID::Y), worker.synth());
	}
	else if (unmap)
	{
		struct summand_t {
			RTLIL::SigSpec sig;
			bool do_subtract, is_signed;
		};

		std::string src = cell->get_src_attribute();
		std::vector<summand_t> summands, products;

		RTLIL::SigSpec bit_terms;

		for (auto &term : macc.terms) {
			summand_t this_summand;
			this_summand.do_subtract = term.do_subtract;
			this_summand.is_signed = term.is_signed;
			if (GetSize(term.in_b)) {
				int product_width = std::min(width, GetSize(term.in_a) + GetSize(term.in_b));
				this_summand.sig = module->addWire(NEW_ID, product_width);
				module->addMul(NEW_ID, term.in_a, term.in_b, this_summand.sig, term.is_signed)->set_src_attribute(src);
				products.push_back(this_summand);
			} else if (GetSize(term.in_a) == 1 && !term.is_signed && !term.do_subtract) {
				// Mimic old 'bit_terms' treatment in case it's relevant for performance,
				// i.e. defer single-bit summands to be the last ones
				bit_terms.append(term.in_a);
			} else {
				this_summand.sig = term.in_a;
				summands.push_back(this_summand);
			}
		}

		for (auto &bit : bit_terms)
			summands.push_back(summand_t{bit, false, false});

		// every product gets its own adder
		summands.insert(summands.end(), products.begin(), products.end());

		if (GetSize(summands) == 0)
			summands.push_back(summand_t{RTLIL::SigSpec(0, width), false, false});

		summand_t acc = summands.front();
		for (int i = 1; i < GetSize(summands); i++)
		{
			summand_t nxt = summands[i], res;
			bool acc_narrow = GetSize(acc.sig) < width;
			bool nxt_narrow = GetSize(nxt.sig) < width;
			bool is_signed = acc_narrow ? acc.is_signed : nxt.is_signed;

			// one signedness for both operands
			if (acc_narrow && nxt_narrow && acc.is_signed != nxt.is_signed) {
				acc.sig.extend_u0(width, acc.is_signed);
				nxt.sig.extend_u0(width, nxt.is_signed);
				is_signed = false;
			}

			res.sig = module->addWire(NEW_ID, width);
			res.do_subtract = acc.do_subtract && nxt.do_subtract;
			res.is_signed = is_signed;
			if (acc.do_subtract == nxt.do_subtract)
				module->addAdd(NEW_ID, acc.sig, nxt.sig, res.sig, is_signed)->set_src_attribute(src);
			else if (acc.do_subtract)
				module->addSub(NEW_ID, nxt.sig, acc.sig, res.sig, is_signed)->set_src_attribute(src);
			else
				module->addSub(NEW_ID, acc.sig, nxt.sig, res.sig, is_signed)->set_src_attribute(src);
			acc = res;
		}

		acc.sig.extend_u0(width, acc.is_signed);
		if (acc.do_subtract)
			module->addNeg(NEW_ID, acc.sig, cell->getPort(ID::Y), acc.is_signed)->set_src_attribute(src);
		else
			module->connect(cell->getPort(ID::Y), acc.sig);
	}
	else
	{
		MaccmapWorker worker(module, width);
		RTLIL::SigSpec bit_terms;

		for (auto &term : macc.terms) {
			// Mimic old 'bit_terms' treatment in case it's relevant for performance,
			// i.e. defer single-bit summands to be the last ones
			if (GetSize(term.in_a) == 1 && GetSize(term.in_b) == 0 && !term.is_signed && !term.do_subtract)
				bit_terms.append(term.in_a);
			else if (GetSize(term.in_b) == 0)
				worker.add(term.in_a, term.is_signed, term.do_subtract);
			else
				worker.add(term.in_a, term.in_b, term.is_signed, term.do_subtract);
		}

		for (auto bit : bit_terms)
			worker.add(bit, 0);

		module->connect(cell->getPort(ID::Y), worker.synth());
	}
}

YOSYS_NAMESPACE_END
PRIVATE_NAMESPACE_BEGIN

struct MaccmapPass : public Pass {
	MaccmapPass() : Pass("maccmap", "mapping macc cells") { }
	void help() override
	{
		//   |---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|---v---|
		log("\n");
		log("    maccmap [-unmap|-tree] [selection]\n");
		log("\n");
		log("This pass maps $macc cells to yosys $fa and $alu cells. When the -unmap option\n");
		log("is used then the $macc cell is mapped to $add, $sub, etc. cells instead: a\n");
		log("left-deep chain with the addends first, so that every product has its own\n");
		log("adder.\n");
		log("\n");
		log("With -tree it is mapped to $add and $sub cells too, as a balanced tree, each\n");
		log("cell as wide as its value needs, a product with a constant as the sum of its\n");
		log("signed digits. Where a carry chain adds at one lookup table a bit this takes\n");
		log("about half of what the full adders do.\n");
		log("\n");
	}
	void execute(std::vector<std::string> args, RTLIL::Design *design) override
	{
		bool unmap_mode = false, tree_mode = false;

		log_header(design, "Executing MACCMAP pass (map $macc cells).\n");

		size_t argidx;
		for (argidx = 1; argidx < args.size(); argidx++) {
			if (args[argidx] == "-unmap") {
				unmap_mode = true;
				continue;
			}
			if (args[argidx] == "-tree") {
				tree_mode = true;
				continue;
			}
			break;
		}
		extra_args(args, argidx, design);

		for (auto mod : design->selected_modules())
		for (auto cell : mod->selected_cells())
			if (cell->type.in(ID($macc), ID($macc_v2))) {
				log("Mapping %s.%s (%s).\n", mod, cell, cell->type.unescape());
				maccmap(mod, cell, unmap_mode, tree_mode);
				mod->remove(cell);
			}
	}
} MaccmapPass;

PRIVATE_NAMESPACE_END
