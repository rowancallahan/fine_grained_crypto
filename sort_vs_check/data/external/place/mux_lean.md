# MUX(n,w) lower bound in Lean (warm-up for PLACE)

1. Proved (SortVsCheck/MuxBound.lean): any B2 circuit computing shared-address MUX(n,w) with b address bits has size + w >= n*w (so size >= (n-1)w); with 2^k < n for all k < b and w >= 1, size + w >= n*w + b.
2. Method: a fan-in-2 program with o outputs depends structurally on at most size + o inputs (`inputSupport_card_le`); every data bit and every address bit is semantically relevant, hence read.
3. NOT proved: the per-data-bit bound size >= 2nw - c; stated as `MuxSharedOpen c n0` (open Prop). The proved bound loses a factor 2 (counts each data bit once, no gate elimination).

## Theorems
- `support_card_le`: |union of wireSupport over W| <= g + |W| (induction on program; last gate replaced by its <=2 argument wires).
- `inputSupport_card_le`: `C.inputSupport.card <= C.size + o`.
- `IsMux b C`: for all flat data d, address a < n, output j: `C.eval B2 (muxInput b d a) j = d (pos a j)`; address little endian (`addrBits`).
- `mux_reads_data_bit`, `mux_reads_addr_bit`, `mux_size_add_ge`, `mux_size_add_ge_addr`.
- Axioms: propext, Classical.choice, Quot.sound only.

## Towards 2nw - c (not done)
The existing gate-elimination infrastructure (`readers_drop`, `drop_set`, `restrict_circuit`, `triv_cmp` in TwoKey/TwoKeyCore/Monotone) counts classes of a straight-line family under input substitutions. A per-bit kill for B2 would: fix data bit x_{j,i} := 0 via `restrict_circuit` (substitution `e`, `he` atoms), take the reader class of that variable (`RK`), and show a second death: under address a = j the output i equals x_{j,i}, so the reader's partner must be a gate that also depends on the address / other words and that merges after fixing (the NAND analogue is `three_deaths` in Nand/PerBit.lean). Obstacle: B2 readers can be degenerate (xor/and with sharing), so the 2-kill needs a case analysis like Nand/PerBit but over all 16 binary ops; shared address across w columns only helps (address gates are common, data readers are per column).

## Feeding PLACE (corrected)
The earlier paragraph here was wrong. With the advice FIXED to one valid rank pattern pi, the promise forces the key order to agree with pi, and output position r is the fixed key pi^{-1}(r): a projection (a wire), not a MUX. The advice is a constant after the restriction, so there is no select input left, and the restricted circuit can have size 0.
A MUX does arise when the advice VARIES together with the keys (variable-prefix reduction, external review in data/astra/PLACE.md on main): give key i the prefix pi(i) and an arbitrary payload d_i, with advice pi. The promise holds for every payload, and output r carries d_{pi^{-1}(r)}. With pi(i) = i XOR a (prefix and advice are literals of the address a), output position 0 carries d_a: a shared-address MUX(2^b, t) obtained by literal substitution (size does not grow). With `mux_size_add_ge` this would give PLACE(2^b, b+t) >= (2^b - 1) t. That is linear in n*t, below the 4nw checker, so it does not separate.
