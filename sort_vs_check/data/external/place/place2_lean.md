# PLACE(2,w) lower bound in Lean (`SortVsCheck/Place2.lean`)

**Plain summary**
1. Proved: every B2 circuit solving PLACE(2,w) (one advice bit per key, promise ties advice to order) has at least 3(w-1) gates (`place2_lower`, `place2_lower_width`); axioms: propext, Classical.choice, Quot.sound only.
2. Open: `Place2LowerOpen` = size >= 4w-2 (the upper bound; exact values 2, 6 at w=1,2; 3(w-1) gives 0, 3). The gap is one gate per bit pair.
3. The existing two-key sorter bounds (`SortFamBound 2 w (4w-1)`) do NOT transfer: their restrictions fix or identify top key bits freely, which violates the promise unless the advice is tied to them.

## Proof
* Restriction that respects the promise: advice `(r0, r1) = (s, not s)`, top key bits `(a_0, b_0) = (s, not s)`, low bits `a_j = u_j`, `b_j = v_j` free (k = w-1 pairs). Then rank 0 < rank 1 iff s = 0 iff a < b, so the promise holds for every assignment, and the circuit becomes the conditional swap: min_j = s ? v_j : u_j, max_j = s ? u_j : v_j. The top outputs are constants and contribute nothing.
* Substituting an input by a negated input is not an `Atom` restriction, so `restrict_circuit` does not apply; `place2_restrict_circuit` redoes it for literals (negated inputs are free in B2; an output that is a negated input would be a nontrivial function that is trivial, excluded by hypothesis).
* Gate elimination on the family of gate functions (`swap_family_bound`, induction over pairs): fix `u_j := 0` (`stepB`: the first gate reading `u_j` dies, 1 class); then fix `v_j := 0` (`place2_kill_two`: the two output classes `s and v_j`, `(not s) and v_j` become constants, 2 classes). That is 3 classes per pair, other pairs untouched. Total N >= 3k, and N <= number of gates.

## Why not 4 per pair, and why the sorter argument does not transfer
* Optimal swap uses d = u^v, t = s&d, u^t, v^t: 4 per pair. In the second step the first gate reading `v_j` can coincide with an output class (t = out0 after `u_j := 0`), so only 2 classes can be claimed there. A fourth class needs a merge argument (d and t become the same class as an output after fixing), not a collapse.
* Sorter proof: top bits (x, y) free, x&y and x|y are two extra classes, symmetric in (x, y). Under the promise the top bits are determined by advice (a_0 = s, b_0 = not s above), so these two classes do not exist (constants), and only the swap remains. Advice variables are `r1 = not r0` forced, so no restriction may fix the advice freely: only substitutions that keep `r1 = not r0` and the order promise.
* Lower bits (w-1 pairs, 3 each) are the part that transfers; that is where the sorter proof gets 4 per bit; the gap 4 vs 3 is the open step.
