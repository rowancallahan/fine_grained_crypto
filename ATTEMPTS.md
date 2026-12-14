# Attempts log: statements 5 and 6

Model throughout: CSLib circuits over the full binary basis B2 (any 2-input gate costs 1),
size = number of gates. `N = n * w` input bits.

## Reference points

- Checker upper bound proved here: `(n-1)(4w-3) + (n-2)` gates in B2, so `b = 4`.
  For `w = 1` this is `2n - 3`.
- Trivial sorting lower bound proved here: `n * w` (every output is its own gate).
- Best known lower bound for any explicit function in this model: about `3.1 N`
  (Find–Golovnev–Hirsch–Kulikov, Li–Yang). complexitylib has `4n - 9d` for affine dispersers
  and Schnorr-type `2n - 3` bounds, none for sorting.

## Statement 6 (constant-factor gap `a > b`)

### A1. General `w`: sorting ≥ `a·N` with `a > 4`. Not attempted.
Needs a bound above `4N` for an `N`-input function in B2. No technique known reaches this.
The many outputs do not help beyond `+N` with current methods. Status: open.

### A2. `w = 1`, additive separation. PROVED (see `SortVsCheck/Threshold.lean`, `OneBit.lean`).
Sorting `n` one-bit keys is computing all `n` threshold functions. Count distinct non-trivial
gate functions up to complement ("classes"). Fixing one input to a constant removes at least
two classes: the first gate that depends on the input, and one output that becomes constant
(AND under 0, OR under 1). Induction gives `2n - 2`. The checker has `2n - 3`.
Result: for every `n ≥ 2`, min sorter size > min checker size at `w = 1`. Additive gap of 1,
not a constant factor.

### A3. `w = 1`, constant factor: sorting ≥ `3n - 4`. PROVED (`SortVsCheck/Threshold52.lean`).
Same class-counting framework. Let `g` be the first non-trivial gate, a function of two inputs
`x, y`. Call a function *factoring* if it depends on `(x, y)` only through `g(x, y)`. Let `g*`
be the first non-trivial non-factoring gate; one of its inputs is `±x` or `±y`. Fix that
variable to a constant `c`: three classes die, namely `g` (becomes a function of one variable),
`g*` (one input becomes constant, so it collapses onto its other input, which is an earlier,
different class) and one output (AND under 0, OR under 1, chosen to differ from `g*`).
So `N(n) ≥ N(n-1) + 3` for `n ≥ 3`, giving `3n - 4`. Against the `2n - 3` checker this is a
ratio of 3/2 asymptotically: statement 6 restricted to `w = 1`.
History: my first paper proof had a second case (fix two variables, five classes die) and gave
only `⌊5n/2⌋ - 3`. During formalization the second case turned out to be unnecessary.
Not known to be tight: exact search will say for small `n`.

### A4. Padding from `w = 1` to general `w`. Fails.
Restricting low bits to 0 embeds 1-bit sorting, giving only `sort(n, w) ≥ sort(n, 1)`. No factor `w`.

### A5. Swap-count / Cayley distance argument. Different model.
"A permutation with `k` disjoint transpositions needs `k` swaps to undo" is true when the only
operation is a swap. In circuits a known rearrangement is free wiring (0 gates), so the argument
gives no circuit bound. Candidate for a separate restricted-model theorem.

## Statement 5 (`w · n · log n`)

### B1. Farhadi–Hajiaghayi–Larsen–Shi 2019. Conditional; not usable.
Follows from the Li–Li (multiple-unicast) network coding conjecture. Not assumed here.
Note: openai/math (tapes paper, `history.tex`) cites two Oct 2026 preprints claiming the
conjecture is false (arXiv:2610.09367, arXiv:2610.10108). Not verified.
Their bound has shape `n (w - log n) log n`, so at `w = log n` exactly it gives nothing;
a safer form of statement 5 asks `2 log n ≤ w`.

### B2. Gate elimination / class counting. Fails by design.
Removes O(1) gates per fixed input, so it cannot exceed `c · N` for a constant `c`.

### B3. openai/math "The matrix multiplication exponent is nine fourths" (Nov 24, 2026). Unverified lead.
Theorem 2.2 there (Lean: `manyList_full` in `OAI/LinearAlgebra/MatrixExponent/BatchDescent/Hard.lean`)
claims tensor networks testing distinctness of `2^w` words of `2w` bits need volume
`> N · w^σ`. A B2 circuit embeds in that model at constant cost, and sorting plus an
adjacent-compare layer decides distinctness, so it would imply sorting `n` keys of `2 log n`
bits needs `Ω(N · (log n)^σ)` gates for a small `σ > 0`: a superlinear bound, weaker than
statement 5. Not used: different toolchain (Lean 4.34.1), not compiled here, and it belongs to
a family that also claims VP ≠ VNP. The brief also forbids importing it.

### B4. Other openai/math circuit papers. Nothing transfers.
- Hamiltonian cycle / permanent (Nov 24): arithmetic circuits, tensor prices, loses polynomial
  factors; no Boolean analogue.
- Matrix multiplication upper bounds, permanent–determinant: algebraic.
- Fourier `n √log n` bound: linear circuits only (time-expansion uses linearity).
- ETH paper: superlinear bound for a diagonal E^NP language, not an explicit function.
- Depth-three bound: bounded depth only.
