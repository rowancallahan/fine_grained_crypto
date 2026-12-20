# Task 1 — literal and merge restrictions under `ExactMaskP`

Failure of the five-class conclusion forces losses 3, 3, 1 along the stated
all-zero chain. The resulting width-`w+1` sorter has exactly `8(w+1)-4`
classes. A route that uses the previous-width bound is to test
order-preserving key embeddings other than fixing all three top bits. The
next candidate is duplication of the leading bit of each shorter key. This
gives a concrete check in the literal case where the XOR mask uses that bit
of the same key.

## Candidate alternative peel

Map each shorter key with bits `(b₀,b₁,…,b_w)` to
`(b₀,b₀,b₁,…,b_w)`. The map is strictly order preserving, so the lower
`w+1` output bits of each sorted key give the shorter sorter. This
substitution sends atoms to atoms. Use `sl_cmp` and `isWire_cmp` as in
`peel_of_zero` in `Cell33L7.lean`. More generally, an identical bit
insertion at every key preserves order if the inserted bit is constant or
duplicates an earlier bit of that key. Under `ExactMaskP.noPeel`, each such
image must lose at most seven classes.

Count losses with `drop_set` in `TwoKey.lean`. Under leading-bit
duplication, each original top rank output has the same image as the
corresponding next-bit rank output. The original top outputs give three
distinct nontrivial classes that can be omitted simultaneously: each
next-bit output class is outside the set of original top-output classes
since, on equal original tops, each next-bit output can vary with the
low bits. In the literal case `g = x XOR l` (up to complement) in
`S2`, arbitrary lifts of `g` to `S` need not die under duplication.
There is a fourth loss if a lift is globally the XOR of the two duplicated
bits of one key: its image is constant and its original class differs from
the three top outputs. In the merge case one can count a lifted pair only
after showing equality of normalized images under the new substitution.
The equality on `top_i=x=0` alone does not imply that equality.

## Immediate subproblem

Construct the leading-bit-duplication peel lemma and derive its exact
class-count obligation from `ExactMaskP.noPeel`. Then test whether the
seven losses in the all-zero chain lift to the duplication substitution,
starting with globally realized same-key XOR literal masks. Even there,
only the four losses above have been identified. The all-zero classes
under each step cannot simply be counted again under duplication.

At the all-zero restriction itself, the general bookkeeping lemma is the
equality case of `drop_set` (`drop_set_tight` in `Cell33Exact.lean`): after removing the three K classes from
`S2`, every remaining class has a distinct nontrivial image under
`x := 0`. For a literal mask `g|x=0 = ±l`, no gate outside K can be
computed using `g` and a wire restricting to a constant or `±l`:
the resulting image is trivial. In the merge case `g|x=0 = ±h|x=0`
with nontrivial image, a gate outside K computed from `g` and `h`
must belong to the class of `h`, by the same injectivity. This gives two
local filters for tracing candidate gates before considering a different
peel.

## Verification status

`AstraTightFilters.lean` proves both local filters. Apply
`tight_mask_gate_filter` with the all-zero substitution, the three killed
classes K, and the exact loss hypothesis. A nontrivial gate outside K
with the indicated parents forces a nontrivial mask image, excluding the
literal case. In the merge case the last conjunct identifies the gate
with every surviving representative of that image up to complement.
The same argument applies to a singleton K.
`AstraDup.lean` verifies the leading-bit duplication peel for any number
of keys and proves the seven-class loss ceiling under `ExactMaskP`.
`IsSort.dupLead_rank` proves the top two output bits coincide at each
rank after duplication. `AstraDupLoss.lean` proves that these three
collisions add to the number of nontrivial classes becoming trivial.
Under `ExactMaskP` at most four such classes can become trivial.
Forcing five would suffice for a contradiction. The general literal
and merge cases remain open.
