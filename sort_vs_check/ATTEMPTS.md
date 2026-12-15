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

## Prior work check (literature agent, Dec 14 2026)

Only github.com was reachable; arXiv, ECCC and publisher sites were blocked, so no paper was
read in full. Items marked (snippet) rest on search-result abstracts, (memory) on recall.

- Statements 3 and 4: folklore.
- `2n - 2` for sorting bits: Schnorr's 1974 `2n - 3` theorem applied to the single output
  `T_2` already gives `2n - 3`; the generic theorem is in complexitylib
  (`two_mul_sub_three_le_size_of_threeDistinctPair`). New only as a formal instance.
- `3n - 4` for all thresholds of `n` bits: no reference found. Stockmeyer 1977 proves
  `2.5n - O(1)` for congruence-type symmetric functions and does NOT cover thresholds
  (`T_2` has circuits of size `2n + o(n)`) (snippet). Not checked: Lamagna–Savage 1973/74,
  Red'kin, Wegener's 1987 book ch. 5. Status: unclear, possibly new, modest.
- Sorting `n` bits has linear-size circuits (count, then decode; Muller–Preparata 1975)
  (memory), so for `w = 1` only constants can differ.
- "Sorting harder than checking" is classical in restricted models: bounded depth (sortedness
  is in AC0, sorting bits gives majority, not in AC0), comparison model (`n - 1` vs `log n!`),
  monotone circuits (`Ω(n log n)` for sorting bits; the checker is not monotone). No paper found
  posing the constant-factor question for unrestricted circuits.
- Statement 5: the known open problem (Farhadi–Hajiaghayi–Larsen–Shi 2019; Asharov–Lin–Shi).
  Two Oct 2026 preprints claim the underlying conjecture is false (snippet, not read).
- Fine-grained definitions: Hiltgen 1992 (feebly one-way, same model), Hirsch–Nikolenko 2009
  (feebly secure trapdoor, 25/22), Degwekar–Vaikuntanathan–Vasudevan 2016. Ours is Hiltgen's
  size gap plus an average-case error; nothing conceptually new.
- Repositories: `anthropics/formal-math` exists (six Lean projects, nothing on sorting);
  `google-deepmind/alphadev` is assembly instruction counts, not circuits.

## Reusable techniques (running list)

- T1 Class counting (Threshold.lean): count gate functions up to complement that are not constant/±input; restrict one variable, show ≥ c classes die. No circuit surgery. Gives 2n−2 (c=2), 3n−4 (c=3).
- T2 Restriction + disjoint gate sets (MultiBit.lean): restrict inputs so some outputs become constant; those output gates are disjoint from the gates still non-trivial after restriction. Adds bounds: n·w + 2n − 4.
- T3 Output uniqueness (Trivial.lean): a sorter's output is determined, outputs are pairwise distinct non-input functions ⇒ one gate per output.
- T4 Synthesis combinators (Checker.lean): upper bounds as cost algebra over a `BasisCosts` structure; one proof serves B2 and De Morgan.
- T5 Concrete circuits by `decide +kernel` (SmallCases.lean): upper bounds for fixed (n,k). Exact lower bounds for fixed (n,k) currently only by SAT (UNSAT), not in Lean.
- T6 Candidates not yet used: "pairing" encoding (p, p⊕q) from Demenkov et al. for adder-based sorters; SUM_n + binary→unary decoder as sorter for k=1 (16 gates at n=5 vs 18 for the comparator network).

## Literature update (alphaXiv read, 2026-12-14)

- FHLS/ALS/Lin–Shi: lower bounds are conditional on Li–Li; ALS Thm 1.4 needs payload w > log n − k. All asymptotic. ALS states no unconditional bound is known.
- Li–Li: two Oct 2026 preprints (2610.09367 with Lean; 2610.10108 Braverman–He) claim it false. Unverified by us. Conditional bounds then say nothing.
- 3n−O(1) for all thresholds in B2: not found; classical sources (Lamagna–Savage, Red'kin, Wegener) still unread. Known: SUM_n ≥ 2.5n−O(1) (Stockmeyer), exact SUM_n = 2,5,9,11 for n=2..5 (Knuth).
- Exact B2 sizes for sorting n bits (2,6,10) or k-bit comparators/checkers: no published table found.
- pequalnp.com redirects to opengoat.com (blocked by session network); public repo rustling-inc/opengoat-checker holds only a checker stub, no circuit bounds.

## Patterns in the exact data (2026-12-14; candidates, not conjectures yet)

Exact (SAT for minimality, Lean for the circuit): check(n,1) = 1,3,5,7 (n=2..5); check(2,k) = 1,5,9 (k=1..3);
sort(n,1) = 2,6,10 (n=2..4); sort(2,2) = 9. Ranges: check(3,2) 8–10, sort(5,1) 11–16, sort(2,3) 11–18.

- P1 check(n,1) = 2n−3: fits all 4 points; equals the proved upper bound. Proof target (CheckerLower).
- P2 check(2,k) = 4k−3: fits all 3 points; equals the ripple comparator. Proof target.
- P3 The checker formula (n−1)(4k−3)+(n−2) is NOT tight in general: gives 11 at (3,2), SAT found 10.
  The 10-gate circuit shares work on the middle key b between the two comparisons (b0 XOR'd with both low-bit
  borrow signals, results merged by OR/XOR/AND) instead of two separate comparators + AND.
- P4 sort(n,1) = 2 × (optimal comparator count) for n ≤ 4 (= 4n−6). Cannot persist: comparator counts grow
  like n log n but adder-based sorters are linear; already sort(5,1) ≤ 16 < 18.
- P5 Optimal sort(2,2): top bits by AND/OR; max-low by a 3-gate select; min-low = (a1 XOR b1) XOR max-low.
  Reusable identity: per bit position, XOR of outputs = XOR of inputs (a sorter permutes keys). One output
  per bit column is determined by the others and the inputs.

## open-goat/pequalnp-proofs sweep (2026-12-14, partial read: Defs/, CircuitLowerBounds/, ~18 other files; 147k Outside/ files unread)

- No theorem on sorting, k-bit comparison, thresholds in B2, or any exact B2 size. Nothing to import.
- Has a B2 definition (Defs/BinaryCircuit.lean) unused by the proofs read; most exact results are in {AND,OR,NOT} fan-in 2.
- T7 (lead) LRAT link: Library/LRAT/Link.lean `lower_of_unsat` — SAT encoding of "circuit with ≤ s gates exists" + LRAT UNSAT
  certificate checked by `decide +kernel` ⇒ size ≥ s+1, on standard axioms only. Covers monotone and AND/OR/NOT; a 16-op (B2)
  version would have to be written. Unverified by us.
- T8 (lead) TableSearch + `decide +kernel`: reachable-truth-table search certifying tiny lower bounds (their Maj3 = 4 in AND/OR/NOT).
- T9 (idea only) `fix_many` in MetaComplexity/Helpers/PermInputs.lean: template for "fix inputs in order, charge gates" arguments;
  its 2-gates-per-input step is false in B2 (XOR does not collapse under a constant).

## New open statement added 2026-12-14 (user's stated goal: some separation for every n and k)

`strictSeparation_all` (Margins.lean:65, `sorry`): ∀ n ≥ 2, w ≥ 1, some B2 checker is strictly smaller than every B2 sorter.
This is an addition, weaker than statement 6 (constant-factor gap) and incomparable in form; statements 5 and 6 are unchanged.
Proved cases: w = 1 all n (`strictSeparation_one_bit`), n = 2 all w (`strictSeparation_two_key`), (3,2) (`strictSeparation_three_two`).
Needed for the rest: sorter lower bound > (n−1)(4w−3)+(n−2); have 2nw+n−4. Any uniform "sort as cheap as check" trick is refuted by the proved cases.

## Masking gate (CheckerExact.lean, 2026-12-14)

- T10 `Mask.masking_dichotomy` (proved, general): fixing variable t := c either kills 2 classes, or the family is "masked":
  every dependence on t goes through one gate g = op(t, h). `Mask.drop_one`: one class always dies.
- One-bit checker 2n−3 reduced to `MaskedTarget` (open Prop): the case where both ends of the window are strictly masked.
- Not proved: any unconditional c·n−d with c > 1 for the one-bit checker (best: n−1).
- Why: masking occurs in OPTIMAL checkers (e.g. ¬((x1 ∨ (x0 ⊕ x2)) ⊕ x2), 3 gates); exhaustive search at n=4 finds families where
  no single restriction kills two classes. Any proof needs a global quantity, not a bounded local step.
- Lead (unproved): at a masked end replace g by a fresh variable ("cut"), aim for N ≥ 2|W| − 3 + (number of cuts).

## Literature update 2 (alphaXiv, 2026-12-14)

Read directly: Sergeev, "Complexity of basic boolean operators for digital circuit design" (arXiv 2603.24319, B2 survey);
Carmosino–Dang–Jackman (arXiv 2602.17942, 2604.23958); Kulikov–Pechenev–Slezkin (2102.12579); Dalirrooyfard–Lincoln–V. Williams (2008.06591).
- PRIOR ART for one-bit sorting: survey gives C(SORT_n) ≥ 3n−6 (Kloss–Malyshev 1965: 2n−3 per non-extreme component, plus
  multi-output bound) and ≤ 6.5n+O(√n). So "3n−O(1) for all thresholds" is KNOWN; our 3n−3 improves the constant by 3. Earlier
  note "no reference found, possibly new" is superseded. Kloss–Malyshev and Lamagna–Savage themselves still unread.
- Comparator CMP_k: survey lists upper bound 4k−3, lower bound column empty. Our 2k−1 (checker) / observed 4k−3 for k ≤ 3 not contradicted.
- Related: Red'kin 1981 C(ADD_n) = 5n−3 exact; Paul 1977 C(MUX_n) ≥ 2n−2; Stockmeyer THR bound.
- Masking gate (x ⊕ h only reader of x): standard remedy is substituting a FUNCTION for x (Paul 1975; Demenkov–Kulikov 2011 affine
  substitutions; measure μ = gates + inputs). Works for affine dispersers because they stay hard under affine restrictions; sorting /
  sortedness are not closed under such substitutions — that is the obstacle here.
- NOT verified (pre-arXiv or not indexed): Hiltgen 1992/1998 "factor ≈ 2"; Hirsch–Nikolenko 25/22; Degwekar–Vaikuntanathan–Vasudevan;
  Ball–Rosen–Sabin–Vasudevan. These remain "from memory / user-supplied, unverified".
- Unread leads: Mishra–Santhanam ECCC TR26-260 (claimed 4n−O(log n) explicit bound, unrefereed); a Lean note by Gegenschatz
  formalising Schnorr-type bounds (AI-written, unrefereed).

## Attempt at > 4nw / per-key step (Layered.lean, 2026-12-14): not achieved

- Proved: at EVERY bit level a sorter has ≥ 3n−3 gates non-trivial under that level's restriction (`level_gates`);
  hence (3n−3)·w ≤ Σ_g (number of levels where g is non-trivial) (`layered_overlap_B2`); a size bound only if no gate
  serves two levels (`layered_of_separated_B2`, conditional on that hypothesis).
- Fails: disjointness across levels is false for general straight-line families (u_i = x_i ∨ y_i or x_i ⊕ y_i feeding a shared circuit).
- Per-key step 4w−2 (`KeyStep`): not proved; technique gives ~2 classes per fixed bit, best anywhere in project is 3.
- BARRIER: the absolute route to `strictSeparation_all` needs sorter ≥ ~4·N gates on N = n·w inputs. Best published B2 lower
  bounds for explicit functions are ≈ 3.1·N (Li–Yang 2022, as cited in papers read). So this route asks for a new record
  circuit lower bound. Realistic next absolute target: ~3nw (conjecture: zeroing a block x loses at least the cost of the
  functions of x alone; no counterexample, no proof).
- Alternative not needing absolute bounds: a size-DEcreasing transformation sorter → checker (current reduction adds 2nw−1).

## Note on the one-way-gap target (2026-12-14)

User's target: forward cost s, inversion cost ≥ 2^400 · s at ≥ 1024-bit inputs. This is a CONSTANT-factor gap (or a
fixed-size statement), so it does NOT imply P ≠ NP; only a super-polynomially growing gap would. The obstacle is proof
technique: best proved B2 lower bounds for explicit functions are ≈ 3.1 gates per input bit. Not known to be impossible.

## Experiments on minimum sorters (data/experiments/results.md, 2026-12-14; SAT, capped; (2,1),(3,1) exhaustive, (2,2) sampled, (4,1) networks only)

- No minimum sorter found contains sortedness or a pairwise comparison as a gate function (0 of 26 distinct gate-function sets).
  So "a sorter computes the check internally" is false at small sizes.
- Minimum size of a circuit outputting sorted keys AND sortedness: SORT+1 in all solved cases ((2,1): 3, (3,1): 7, (2,2): 10).
- Restriction identity (2 keys, w+1 bits, low bits := 0,1 ⇒ low bit of min = [a' > b']) verified for w ≤ 3; in sampled minimum
  SORT(2,2) circuits 5–7 of 9 gates die under it.

## T11 Kernel-checked gate-list search (Tiny/Check22.lean, 2026-12-14)

`Chk22.search` + `cover_exists` + `search_sound`: any SL family is covered by a list of ≤ N gate truth tables built one gate at a
time; `decide +kernel` shows no list of 3 gates reaches a given 3-variable function. Standard axioms only (no native_decide).
Used for check(2,2) ≥ 5 (exact, with the 5-gate circuit): fix a1 := 1 (one class dies), residual maj(¬a0,b0,b1) needs N ≥ 4.
Reusable for other tiny exact lower bounds (3 variables, depth ≤ 3–4 feasible in ~40 s).

## Relative route (Relative.lean, 2026-12-14): size-DEcreasing sorter → checker, different widths

- T12 `realize`/`circuit_of_sl`: an SL family with N classes is computed by a circuit with ≤ N gates ⇒ class-drop statements become circuit transformations.
- `checker_of_sorter_two`: sorter of 2 keys, w+1 bits ⇒ checker of 2 keys, w bits with ≥ 3 fewer gates (low bits := 0,1; low bit of MAX = [a' ≤ b']).
- `checker_of_sorter_log`: n ≥ 3, n ≤ 2^t: sorter of n keys, w+t bits ⇒ checker of n keys, w bits with ≥ t+1 fewer gates (index tags make the sort stable).
- `strictSeparation_of_relative`: open Props `LowLevel n` (sorter at w+1 bits ≥ checker at w bits + 4(n−1)+1) and `CheckStep n`
  (one more bit costs a minimum checker ≤ 4(n−1)) imply StrictSeparation n w for all w. `LowLevel 2` proved only via absolute bounds.
- Not achieved: any SAME-width relative inequality. Gain is bounded by (inputs fixed + merges); same width has nothing to fix.
- Note: subagents in this environment have no Agent tool, so leads cannot delegate; delegation must come from the coordinator.

## Block-zeroing conjecture REFUTED (BlockZero.lean, data/blockzero/, 2026-12-14)

Supersedes the Layered note "no counterexample, no proof".
- Counterexamples (computer-found, re-checked by an independent script here; not formalised in Lean): a straight-line family
  containing all outputs of a sorter of 4 keys of 3 bits (verified on all 4096 inputs) with N = 1142 where zeroing the 4 top bits
  loses exactly 8 = 2n classes. Thresholds: n=4 loses 8 (< 3n−3 = 9), n=5 loses 10 (< 12).
- Mechanism (masking at scale): carry every top-bit-dependent value v as v ⊕ m with m an XOR of lower variables never computed alone.
- Consequence: any argument that counts classes lost when a top layer is zeroed is capped at 2n per layer. ManyKey.layer is exact
  at n=4. The (3n−3)·w route by this method is closed; c·n·w with c > 2 needs a different restriction or measure.
- Proved: `thr_block_loss` (loss ≥ 2k−2 for thresholds on a block), `sorter_bound`: 2nw+n−3 (n ≥ 3), conditional `sorter_bound_of_layerLoss`.
- Caveat: these counterexample families are huge (1142 classes); they refute the PROOF METHOD, not the conjectured bound on minimum sorters.

## Feebly one-way track (Feebly.lean, 2026-12-14): our own function with a forward/inverse gap. PROVED

Model B2, worst-case inversion, linear permutations of {0,1}^n. No sorry, standard axioms only.
- T11 Chain counting (`Feebly.chain_bound`): target = rows of the inverse matrix as linear forms. Hypotheses (`Chain`): every row
  contains an anchor column z; for every other column c two rows differ exactly in c. Fix y_c := 0: the two rows merge (one class).
  If all rows have ≥ 3 ones, the first non-trivial gate g(y_a, y_b) is a third class and becomes trivial when a non-anchor one of
  a, b is fixed: 2 classes per variable. Result: N ≥ n − 1 + k when all rows have ≥ k + 2 ones. No masking problem: the adversary's
  gate is the FIRST gate (reads two inputs), not "the first gate reading x".
- Family 1 `fwd n`: y_k = x_k ⊕ x_{k+1}, y_{n−1} = x_0 ⊕ x_{n/2} ⊕ x_{n−1}. Forward ≤ n + 1, inverse ≥ 2n − ⌊n/2⌋ − 3 (`feebly_gap`,
  strict for n ≥ 9, ratio → 3/2). Inverse upper bound n − 1 + ⌊n/2⌋ (not formalised) shows 3/2 is the truth for this function.
- CHANGE of function, and why: ratio 3/2 is tight for family 1 (rows i and i+1 of the inverse differ in one column, so in a path-shaped
  chain some row has ≤ n/2 ones). Replaced the path by a shallow tree. Family 2 `spider n d`: root 0, legs of length d,
  y_v = x_v ⊕ x_{parent v}, y_0 = x_0 ⊕ XOR over legs of (x_0 ⊕ x_{leg end}). Inverse rows = complement of root-to-v path: ≥ n − d ones.
  Forward ≤ n + 1 + 2⌊(n−2)/d⌋, inverse ≥ 2n − d − 3 (`spider_gap`). With d = ⌊√n⌋: (2k−1)·|F| ≤ k·|G| for n ≥ (5k+13)² (`feebly_ratio_two`),
  ratio → 2.
- Dead end noted: "rows pairwise far apart ⇒ n + distance" cannot give a gap when forward ≈ n gates: almost every forward gate is an
  output, which forces inverse rows at distance 1 or weight 2.
- Limit of the technique: one input fixed kills ≤ 2 classes here and the inverse of any such tree map has a 2n-gate circuit, so ratio 2
  is the ceiling of this family.
- Average case: FALSE at ε < 1/2. `fwd_not_oneWay_half`: an (n−1)-gate attacker (guess x_{n−1} := y_{n−1}, then chain) inverts `fwd n`
  on exactly half the inputs. Only the worst-case statement ε = 1 − 2^{−n} holds (`spider_isOneWay_worstCase`).

## Two keys, slope above 4 (lead/two-key, 2026-12-14)

- PROVED `two_key_lower_bound_4w1` (TwoKeyLift.lean): 4w − 1 for w ≥ 2, from `sort22_N` (7 classes) via `two_key_lower_bound_of_base`
  (any class-count base `TwoKeyN w₀ B` ⇒ B + 4(w − w₀)). A base sort(2,2) ≥ 9 (class count) would give 4w + 1.
- Data (data/twokey/README.md, README_w3.md; numeric, not proofs):
  - Menu of sorter-preserving restrictions (brute-force verified): Z(j,c) layer := (c,c); identifications a_j=b_j:=u; duplication
    a_j:=a_k, b_j:=b_k valid ONLY for k < j or k = j+1 (j < k, k > j+1 fails: a middle bit decides first); negated duplication for j > k.
  - Minimal sort(2,2) (165 circuits): one top-bit fixing kills 5 and leaves 4 classes on 163–164 of 165. Base-case target:
    "top-bit fixing kills ≥ 5 or residual ≥ 5".
  - Adaptive menu ("some item kills ≥ 5"): no refutation. w=2 exact SAT: every family with ≤ 11 gates has an item killing ≥ 6.
    w=3,4 annealing (N ≈ 17–40): smallest max-kill 7; D/Dn items alone can be held to 4, Z and EQ items cannot. SAT at w=3 timed out (s=11,12,13: unknown).
  - Functional substitutions a_j=b_j:=h⊕c (h a wire): on available masked families (n=3,4) worse than best constant; on natural circuits ≤ +1.
  - Repo masked builders (blockzero, kadv) cannot build n=2 sorters. No n=2 family resisting the adaptive menu is known.
- Theory note: for a middle layer j, Z(j,0) applied as a_j := 0 then b_j := 0 gives only 1 + 2 robust kills: L_j|a_j=0 = b_j ∧ [b' < a'] can itself be
  the first gate reading b_j. The top layer is better because AND/OR die at the first fixing (step4: 4 kills).
## Column w = 2 closed for all n (CheckerTwo.lean, lead/k2-column, 2026-12-14). PROVED

- Reduction: key i = (h_i, l_i), t_i = l_i && !l_{i+1}. Then k_i ≤ k_{i+1} iff the 1-bit sequence
  (h_i, h_i ⊕ t_i, h_{i+1}) is sorted (also with h_{i+1} ⊕ t_i in the middle). t_{i-1} && t_i = false always,
  so an internal h_i between h_i ⊕ t_{i-1} and h_i ⊕ t_i can be dropped:
  k_{i-1} ≤ k_i ≤ k_{i+1} iff (h_{i-1}, h_i ⊕ t_{i-1}, h_i ⊕ t_i, h_{i+1}) is sorted. 9 gates for two comparisons.
- `CheckerTwo.exists_checker_B2_two`: checker with size + n % 2 ≤ 5n − 5 (5n − 6 odd n, 5n − 5 even n), n ≥ 2.
  New data point: check(3,2) ≤ 9 (check32 had 10; SAT at 8 timed out at 2 min, so 9 is not known optimal).
- `CheckerTwo.margin_two_bit` (n ≥ 3): every sorter ≥ checker + 2 + n % 2 (with `BlockZero.sorter_bound` 5n − 3).
- `CheckerTwo.strictSeparation_two_bit`, `CheckerTwo.strictSeparation_one_two`: ∀ n ≥ 2, StrictSeparation n 1 ∧ StrictSeparation n 2.
- Dead ends on the way (data/k2/): a uniform left-to-right step with a 2-bit state equal to (dead | alive with h = 0 | alive with h = 1)
  needs > 5 gates per step (SAT UNSAT at 3, 4, 5); 2-bit states depending on the last two keys: 5-gate step not found
  (timeouts, so unknown). Direct SAT for check(4,2) at 14–16 gates timed out (unknown).
- Does not extend as is to w ≥ 3: there T_i = [low_i > low_{i+1}] for (w−1)-bit lows, and T_{i-1}, T_i can both hold.
- w ≥ 3 probe (data/kw/, brute force n ≤ 4, w ≤ 3): the reduction itself holds (T_i = [L_i > L_{i+1}] strict comparator on the low
  w−1 bits, x_i = h_i ⊕ T_i), but it costs exactly the generic (n−1)(4w−3)+(n−2). The exact replacement for dropping h_i when T_{i-1}, T_i
  can both hold needs a 5-gate gadget (2–4 refuted by exhaustive search), a net loss of 1 per dropped key. Not tried: sharing carry
  chains of adjacent comparators directly, exact synthesis at (3,3).

## Route B (sort(4,1) ≥ 10 kernel-checked): measured, not done (data/b41/, 2026-12-14)

- C++ exhaustive search (`sfix.cpp`): no chain of ≤ 9 normalised gate classes contains nrm(T1..T4) of 4 variables; nodes 940 / 33k /
  1.41M / 72.7M at lengths 6/7/8/9 (54 s); length 10 finds the sorting network. Cross-checked by a set-based BFS with S4 reduction
  (`bfs.cpp`, `bfs2.cpp`: 140k states at depth 5). These are C++ runs, NOT Lean proofs.
- Lean `decide +kernel` estimate: Check41's search is ~10^6 primitive ops; length 9 here is ~10^9–10^10, so ~4 orders too slow.
- On the 10-gate network every restriction x_i := c kills exactly 4 classes; the induction step only guarantees 3, so the base needs a
  4-kill lemma or a certificate (depth-4 state list, ~22k states with symmetry, likely still too slow). Not pursued: route A closed w = 2.

## Statement change: open separation narrowed (Open.lean, 2026-12-14)

- OLD (Margins.lean:65, `sorry`): `strictSeparation_all : ∀ n w, 2 ≤ n → 1 ≤ w → StrictSeparation n w`.
- NEW: `strictSeparation_open : ∀ n w, 3 ≤ n → 3 ≤ w → StrictSeparation n w` (`sorry`, SortVsCheck/Open.lean:17), and
  `strictSeparation_all` (same statement as before) is now PROVED from it plus the proved cells w = 1, w = 2, n = 2.
- Why: w = 2 is now proved for all n (CheckerTwo), so the one `sorry` covered cells that are no longer open. The overall claim is
  unchanged; only the open part is stated precisely. `strictSeparation_all` moved after CheckerTwo for imports.

## Two keys: base case and 5-kill status (lead/two-key, 2026-12-14, later)

- PROVED: `widthStep_two_four` (WidthStep 2 4), `sortFamBound_two` (4w−1), TwoKeyFive: `step5_of_K4`, `step5_of_unmasked`;
  CONDITIONAL on open `TwoKeyThinMaskedOpen`: `widthStep_two_five_of_open`, `sortFamBound_two_5w` (5w−3).
  `TwoKeyThinMaskedOpen` ⇔ "every sort(2,w+2) family loses ≥ 5 classes under Z(0,false)" (paper).
- sort(2,2) base: `Sort22b` conditional on a finite search; native_decide-checked for 8 (not a kernel proof); C++ mirror for 9.
  Kernel route for 8 (structural, 4 rigidity searches of ~10.8k nodes) estimated 500+ lines, minutes of kernel time: not done.
  Kernel ~1e4 loop iterations/s, ~10 KB per iteration (OOM at ~13 GB): exhaustive 4-variable searches beyond ~1e5 steps are out.
- H1 (thin top: step 1 alone kills ≥ 4) REFUTED by SAT at 2-bit keys (doubly-masked families, s = 10–12); totals there 6–7.
- SORT(2,3) exact: SAT 2-min calls unknown for s = 11..17; cube-and-conquer at s = 13: 244k cubes × 50–100+ s ≈ 100+ CPU-days (stopped;
  tender/twokey-sat23). k8 lead: no class family ≤ 10 for two 3-bit keys (search), 13 extrapolates to ~2 CPU-years.
- Two-key checker in the XOR-free basis U2: ≥ 3w − 1 proved (`checker_size_ge_u2`); XOR reader is the B2 obstruction.

## Two 2-bit keys: TwoKeyN 2 8 kernel-checked (Tiny/Sort22c.lean)

- `sort22_N8 : TwoKeyN 2 8`, `two_key_lower_bound_4w` (4w gates, w >= 2). Standard axioms; no native_decide. Build of the file ~100 s, ~4 GB.
- Route: first_bad gives g, t in {a0,b0}; `stepAc` (stepA for either constant c) gives N(S|c) <= 4 for c = 0,1.
  `rigid`: any SL family of t-independent functions with <= 4 classes containing the restricted min1,max1 has all classes in a 9-class list
  (4 kernel searches, `rigXY`). `code_ok`: every code of the cover list restricts (trivially or) into that list. `badc_le`: with N(S|c) >= 4 and a
  cover list of <= 7 codes, at most one of the 5 non-base codes dies per c (`bud`). `gsearch` (generic pruned gate-list search with soundness
  `gsearch_sound`) then has 22 nodes for the whole family (`main0`, `main2`).
- Why not 9: needs rigidity for <= 5-class families (436k nodes and 59-class lists per (variable, constant), ~12 min kernel each, 4 cases) plus a
  budget-2 main search (~3k nodes in C++). Not built.
## PARKED: average-case one-bit sorting (data/avg/, 2026-12-14; stopped by owner: worst case only)

- MaxSAT tables (`data/avg/maxsat.py`, `table45.txt`; 2-min cap) give the best number of inputs a size-s circuit handles correctly.
  Sort, n=3: 4,4,6,6,7,7,8 (s=0..6); n=4: 5,6,8,8,10,10 (s=0..5); n=5: 6,8,12,13 (s=0..3). Checker (uniform and balanced) in table45.txt.
- Face argument (paper only, NOT in Lean): if C sorts every input of an m-face, the restricted gate family is SL with all m
  thresholds, so size ≥ 3m−3. Faces with a fixed coordinate set partition the cube, so < 2^{n−m} failing inputs ⇒ size ≥ 3m−3.
  ε reached is only 2^{−m}: exponentially small. Class counting itself does not survive partial correctness.
## Two keys, slope above 4 (lead/two-key, 2026-12-14)

- PROVED `two_key_lower_bound_4w1` (TwoKeyLift.lean): 4w − 1 for w ≥ 2, from `sort22_N` (7 classes) via `two_key_lower_bound_of_base`
  (any class-count base `TwoKeyN w₀ B` ⇒ B + 4(w − w₀)). A base sort(2,2) ≥ 9 (class count) would give 4w + 1.
- Data (data/twokey/README.md, README_w3.md; numeric, not proofs):
  - Menu of sorter-preserving restrictions (brute-force verified): Z(j,c) layer := (c,c); identifications a_j=b_j:=u; duplication
    a_j:=a_k, b_j:=b_k valid ONLY for k < j or k = j+1 (j < k, k > j+1 fails: a middle bit decides first); negated duplication for j > k.
  - Minimal sort(2,2) (165 circuits): one top-bit fixing kills 5 and leaves 4 classes on 163–164 of 165. Base-case target:
    "top-bit fixing kills ≥ 5 or residual ≥ 5".
  - Adaptive menu ("some item kills ≥ 5"): no refutation. w=2 exact SAT: every family with ≤ 11 gates has an item killing ≥ 6.
    w=3,4 annealing (N ≈ 17–40): smallest max-kill 7; D/Dn items alone can be held to 4, Z and EQ items cannot. SAT at w=3 timed out (s=11,12,13: unknown).
  - Functional substitutions a_j=b_j:=h⊕c (h a wire): on available masked families (n=3,4) worse than best constant; on natural circuits ≤ +1.
  - Repo masked builders (blockzero, kadv) cannot build n=2 sorters. No n=2 family resisting the adaptive menu is known.
- Theory note: for a middle layer j, Z(j,0) applied as a_j := 0 then b_j := 0 gives only 1 + 2 robust kills: L_j|a_j=0 = b_j ∧ [b' < a'] can itself be
  the first gate reading b_j. The top layer is better because AND/OR die at the first fixing (step4: 4 kills).
## k8-column lead (2026-12-14): key zeroing, masking cap, adaptive restrictions

- PROVED (KeyZero.lean, standard axioms): `sl_key_zero` — zeroing the last key of an SL family containing a sorter of
  n+1 ≥ 3 keys yields a family containing a sorter of n keys with ≥ 2w fewer classes (per bit c_j, MSB first: bit j of the
  smallest output dies, and the first member depending on c_j outside that class collapses onto its other wire).
  `SortFamBound`, `sortFamBound_succ` (B → B+2w), `sortFamBound_of_two`, `size_of_sortFamBound`.
- CONDITIONAL (KeyZeroSep.lean; hypotheses are OPEN): SortFamBound 2 8 44 ⇒ StrictSeparation 3 8;
  SortFamBound 2 8 58 ⇒ StrictSeparation 4 8; SortFamBound 3 8 74 ⇒ StrictSeparation 4 8. Alone the key step gives only
  2nw−2 (< sorter_bound); it transports a family-level two-key bound (e.g. TwoKeyN from lead/two-key) to n = 3, 4.
- VERIFIED (data/keyfix/VERIFY.md, independent checker verify_sl.py): keyfix-notes masked families adv_3_2_0, adv_3_3_0,
  adv_4_2_0 (N = 327/695/759) contain a sorter and lose EXACTLY 2w when the designated key is fixed to 0^w. So a fixed,
  pre-chosen key-fixing scheme is capped at 2w per key (same as layer zeroing).
- NOT CAPPED adaptively (data/keyfix/ALLFIX.md): no family found that loses ≤ 2w + small under ALL 2n extreme fixings
  (key k := 0^w or 1^w). Best (max over fixings / min over fixings): (2,2) exact optimum 7/7 (exhaustive: ≤ 6 impossible),
  (2,3) 18/14, (3,2) 22/18, (3,3) 36/28, (4,2) 22/18 — all plain networks; every masked attempt is far worse.
  kadv_all.py's failure is a genuine obstruction: a masked wire a⊕m with a constant under the fixing restricts to m, so in masked
  ANDs pairs of products coincide; comparison/borrow bits of key k vs others are constant under k := 0^w.
  Rigorous piece ("touch lemma"): every gate reading a key-k variable directly restricts to 0, 1, ±(other wire), so
  loss(k := c) ≥ number of classes of direct readers of key k. Open lead: prove max over the 2n extreme fixings of loss
  ≥ (2 + δ)w for n ≥ 3; nothing proved yet for n ≥ 3.
- FUNCTIONAL substitution x := h ⊕ c (data/keyfix/FUNCSUB.md): beats 2/var on the masked and plain families (designated key,
  greedy: 17.5, 7, 8 per variable on masked (3,2),(3,3),(4,2); 10.5–13 on plain). Caveat: the masked families were built only
  against constant fixing; the restricted function is not a sorter and outputs barely change (non-trivial distinct outputs
  (3,2) 6→6, (3,3) 9→8), so any invariant must charge internal classes. No substitution-closed target class found.
- Analysis (not proved): "first-gate" potential Φ = 2·(relevant vars) + (distinct output classes) (Threshold52 generalised:
  g = a 2-variable member, g* = first non-factoring member, both die) loses on deficits when g or g* is a dying output,
  when no g* exists, or when variables become irrelevant (keys separated). The top column of a 3-sorter forces 2-variable
  outputs (AND/OR of two top bits) once one top bit is fixed, so deficits look ≥ ~1 per layer: estimated ≈ 3nw − O(w),
  enough for (3,8) only if deficits ≤ 12 total, for (4,8) ≤ 6. Not attempted in Lean.
- sort(2,w) UPPER bounds (data/experiments/sort2_upper.md, verified on all inputs): ≤ min(8w−7, 7w−3): 2, 9, 17, 25, 32, 39, 46, 53
  for w = 1..8 (LSB-first carry block, 7 gates per middle bit; 4–6 gates UNSAT for that block). sort(2,3) ∈ [11,17].
  So the key-zeroing route to (3,8) (needs a two-key family bound 44) is NOT refuted by the known upper bound 53.
- GF(2) degree of sorter outputs (data/degree/deg.py, numeric): max output degree = (n−1)w + 1 for all (n,w) with n ≤ 4,
  nw ≤ 12 tested (min/max rows: n, 2n−1, 3n−2, …; for n=3 the median row is 2,3,4,…). Gives only A ≥ (n−1)w AND-type gates
  (Schnorr). With an (unproved) typed elimination step 3X+2A ≥ 6nw this yields ≈ (7n−1)w/3: 6.67w at n=3 (53 < 60 at w=8),
  9w at n=4 (72 < 90) — cannot separate (3,8)/(4,8); fallback only.
- DOUBLING (data/doubling/README.md, numeric): the family form "N(S) ≥ N(S|low=0) + N(S|high=c) + 3(n−1)" is REFUTED as a
  general family inequality: padded families give D = N − N(L0) − N(Hc) ≤ 0 (down to −7 at (2,4); 0 at (3,2)) because junk
  classes non-trivial under both restrictions are counted once in N and twice on the right. In all 165 optimal (2,2) circuits
  no class is non-trivial under both restrictions. Against minima, no circuit found below 2·SORT(n,w)+3(n−1) (smallest N:
  (2,4) 24 vs 21, (3,2) 30 vs 18, (3,4) 73 vs ≥66, (4,2) 50 vs 29), but that form is not inductive over families.
  Verdict: the adaptive single-layer step (WidthStep) is the more provable formulation; doubling follows from it (Lift.lean).
- LAYER MENU (adaptive WidthStep target, data/layermenu/README.md, numeric; menu = Z(j,c), EQ(j), valid D-items, all
  brute-force checked to leave an exact width-w sorter): min over tested families of the MAX kill: (3,2) 18 (local search,
  N=30), (3,3) 21, (4,2) 35, (4,3) 35 vs 4(n−1) = 8, 8, 12, 12. Natural networks kill exactly 7 per comparator at their best
  item; redundant gates never help; masked builders with per-item loss accounting FAIL at every cap 0..64 (8 seeds each), and
  without accounting are destroyed by layer zeroing (max-kill 299–483). Exact SAT (data/layermenu/sat) undecided at (3,2).
  So the data support WidthStep 3 8 and 4 12 with large slack; NO proof idea yet beyond the touch lemma (readers of layer-j
  variables and column-j outputs die under Z(j,c)), which alone gives only ~2n.
- Note (coordinator/owner framing): split patterns (top layer fixed to m zeros, n−m ones) leave two independent sorters; with
  linear per-key/per-layer bounds the recursion alone still gives c·n·w, so an n·log n-type gain must come from elsewhere.
## Two keys: base case and 5-kill status (lead/two-key, 2026-12-14, later)

## sort(2,2) >= 9 by the Sort22c route: measured, not built (data/twokey22/k8.cpp, rig5.cpp, rfU.py)

## Two 2-bit keys: TwoKeyN 2 8 kernel-checked (Tiny/Sort22c.lean)

- `sort22_N8 : TwoKeyN 2 8`, `two_key_lower_bound_4w` (4w gates, w >= 2). Standard axioms; no native_decide. Build of the file ~100 s, ~4 GB.
- Route: first_bad gives g, t in {a0,b0}; `stepAc` (stepA for either constant c) gives N(S|c) <= 4 for c = 0,1.
  `rigid`: any SL family of t-independent functions with <= 4 classes containing the restricted min1,max1 has all classes in a 9-class list
  (4 kernel searches, `rigXY`). `code_ok`: every code of the cover list restricts (trivially or) into that list. `badc_le`: with N(S|c) >= 4 and a
  cover list of <= 7 codes, at most one of the 5 non-base codes dies per c (`bud`). `gsearch` (generic pruned gate-list search with soundness
  `gsearch_sound`) then has 22 nodes for the whole family (`main0`, `main2`).
- Why not 9: needs rigidity for <= 5-class families (436k nodes and 59-class lists per (variable, constant), ~12 min kernel each, 4 cases) plus a
  budget-2 main search (~3k nodes in C++). Not built.
- EXHAUSTIVE class-family search for (3,3) (data/fam14/, C++, search-checked, NOT a proof): validated (2 keys × 2 bits: none
  ≤ 8, a 9-class family found). Three 2-bit keys: no family ≤ 11 classes (2728 CPU-s); two 3-bit keys: none ≤ 10 (432 CPU-s).
  Growth ≈ 60–80× per budget unit ⇒ budget 13 (needed for SortFamBound 3 2 14 / 2 3 14) costs ~0.5–3 CPU-years. DEAD without
  a stronger sound prune ("every non-output class must be used" is not a sound cheap count). (3,3) switched to a hand proof.
- K = 8 gives N(S|c) <= 5. Case N(S|c) = 4: fine (budget 2 dead gates per constant, 9-class lists: ~5.1k leaf nodes in C++).
- Case N(S|c) = 5 (the `|KSet| = 3` thin-top case): a 5-class restricted family may be a 4-class cover plus ANY extra gate, so rigidity is weak:
  class lists have 59 codes, rigidity search itself is 436k nodes per (variable, constant), and the main search has 1.4M (no exception) to 2.6M
  (one extra class per constant) leaf nodes. Kernel cost ~1e6 nodes ~ hours and tens of GB; key-swap / complement symmetry only cuts the
  rigidity searches, not the main search. Not built.

## (3,3) SEPARATED — PROVED (Cell33L7.lean, Cell33Theta*.lean; standard axioms; 2026-12-15)

- `strictSeparation_three_three : StrictSeparation 3 3` (checker 19, every sorter family ≥ 20).
- `widthStep_three_seven : WidthStep 3 7`: for three keys, fixing the top layer to 0 or 1 (best of the two) kills ≥ 7 classes
  at every width ≥ 2. Hence N(3,w) ≥ 7w − 1 for all w ≥ 1 (base 6). Against the checker 8w − 5: separates at w = 3 only
  (w = 4 ties 27 = 27; loses beyond). Per-bit 7 = 2n + 1 vs checker slope 8 = 4(n−1).
- Proof (data/cell33/PROOF.md, independently reviewed): Claim B (a top whose single fixing kills ≥ 3, + `last_two` 4) or THETA
  (each top read by one XOR gate or exactly {AND3, OR3}; no gate reads two tops; the 7th death from the first top output's gate,
  with an unmasking recursion). c = 1 via a proved duality f ↦ ¬f∘¬.
- Open toward all widths: an 8th kill per layer (checker slope). PROOF.md §11: TwoKeyFive's 5-kill step would give 3 + 5 = 8,
  conditional on the analogue of TwoKeyThinMaskedOpen. §12: the mechanism scales as 2n + 1 vs 4(n−1), so it is a base-cell tool.

## Changed statement: `ThinMaskedOpen3` (Cell33Eight.lean)

- Old: no hypothesis on the single fixing `top_i := 0`.
- New: adds the hypothesis that this fixing kills at least 3 gates (`N (S.image …) + 3 ≤ N S`).
- Why: the old form is false (block-zero masked sorters `sorter_3_3_1/2`, found by the two-key lead), which made the conditional theorems using it vacuous. Its only consumer already has this hypothesis, so the conditional theorems are unchanged in form. The new Prop is weaker and still open.
- KEY STEP (KeyStep.lean, data/keyfix/STRATEGIES.md): conditionals proved (KeyStepLin 5 8 16 3 ⇒ sorter/checker ≥ 17/16 for
  n ≥ 12, w ≥ 16; KeyStepStrong(4w−2) + row-3 Props ⇒ all n ≥ 3). Seven proof strategies each stop at a precise step (a ≤ 2 proved).
  REFUTED (verified): any bound on a FIXED key beyond 2w, even with the 0/1 choice — masked families cap one designated key at
  exactly 2w under both 0^w and 1^w (two_3_2_42, two_3_3_1, two_4_2_0). The missing piece is an EXPOSURE lemma across keys.
- ThinMaskedOpen3 restated with the hypothesis kill(top_i := 0) ≥ 3 (unhypothesised form false; blockzero sorters, two-key lead).
- fam14 tender searches COMPLETE (search-checked, not proofs; data/fam14/MANIFEST.md): (3 keys, 2 bits) no family ≤ 12 classes
  (38630 chunks, 1.33e10 nodes); (2 keys, 3 bits) no family ≤ 11 (82888 chunks, 1.02e10 nodes). Every chunk verified present exactly
  once from pushed logs despite ~10 process deaths (30-min background timeout, container restarts).
- SEMANTIC KILL kill' (data/keyfix/SEMANTIC.md, SEM_STRATEGIES.md, ADV_SEM.md): count classes killed OR dead (not needed by the
  residual sorter outputs). Masked capping families: capped key kill' 40–400 (ordinary 2w). Adversary vs kill': none below 4w−2;
  exact (3,1) min max kill' = 4 = 4w; heuristic (3,2) 18, (3,3) 36, (4,2) 20. Rigorous Lemma OUT (kill' ≥ dead mass outside the
  closure of non-extreme outputs; k-independent). Open: DICH (kill + private-cone deaths ≥ 4w − K for some key/value). Lean:
  KeyStepSem → KeyStepLin; KeyStepLog / KeyStepAmortised with ratio conditionals (KeyStepLog.lean). TS-A (layer) does not
  transfer to keys: a key fixing only makes the two extreme ranks constant, both at their absorbing value.

## Exact values, 2-bit column (data/k2/exact.md, 2026-12-14)

- CHECK(3,2) = 9 (SAT, not proved: 5–7 UNSAT; 8 UNSAT via 15 exhaustive first-gate cubes; relies on Knuth normal form + rewiring
  clause; tender/k2-check data/check2). Matches the CheckerTwo construction (5n−5−n%2) at n = 2, 3.
- Single-step kill lemma ("some x_v := c kills ≥ 4 classes") REFUTED by search: n=4 (two 11-class families, all 8 kills = 3,
  exhaustive set-BFS, Python-verified) and n=5 (17-gate threshold circuit, all 10 kills = 3). Two-step kill ≥ 8 holds on every
  sampled and on all L = 10 families at n = 4 (complete); unknown beyond. data/slope/.
- SORT(5,1), SORT(3,2), SORT(2,3): windows unchanged after 30-min SAT runs and C++ BFS (infeasible at n = 5).
- TwoKill n=4, L=11: COMPLETE (C++ chunked set-BFS, 64/64 chunks, checker OK, data/slope/results_L11): no SL family of 11 classes
  containing T1..T4 has TwoKill ≤ 7. With L=10 (only the network, TwoKill 8): every family of ≤ 11 classes has TwoKill ≥ 8.
  L=12 running (512 chunks, data/slope/twokill_dispatch.md). Not a Lean proof.
- TwoKill n=4, L=12: PARTIAL, stopped by coordinator 01:07 (runner containers restarted every ~10 min). 71/512 chunks COMPLETE,
  all found=0 (data/slope/results_L12_partial; chunk list in its README). No conclusion for L=12.
  Complete result stands: every SL family of ≤ 11 classes containing T1..T4 (n=4) has TwoKill ≥ 8 (C++ search, not Lean).
### Isolation adversary (ISO_ADV.md) — ordinary-N IsolationStep 4 4 10 refuted on masked families
Masked families (verify_sl.py-checked) cap max-over-fixings ordinary isolation kill at ~2w+2n−2
((3,3)9, (3,5)11, (4,3)12, (2,6)14) < 4w+4n−10. kill'_dce on the same families stays 92–126.
Any a ≥ 4 isolation step must use kill' or Φ, not raw N.

### Φ measure in Lean (PhiCore.lean, Phi.lean, PhiSep.lean)
Proved: `phi_le_N` (Φ ≤ N), `phi_restrict` (zero-key restriction: Φ(S|ρ) + w + rlNo ≤ Φ(S)), `phiBound_step`,
`sortFamBound_of_phi` (conditional), `strictSeparation_of_phi` / `_three` (conditional, all n ≥ 2, w ≥ 1, K ≤ w+2).
OPEN Props: `PhiLemmaK K` (∃ key permutation, zero-side only, rlNo ≥ 4w − K; data needs K ≥ 3) and `PhiBase2` (ΦBound 2 w (4w−2)).
Caveat: PhiLemmaK models only the 0^w side; data max is over both sides. Degree/ANF/MC routes to K fail (LEMMAK_DEG.md).

### PhiLemmaK 0^w-side data (PHIK_ZERO.md)
213 families. 0-side min-max rl_no: (3,2)4 [adv_sem_3_2_best], (3,3)9 (8 with duals), (3,4)11, (4,2)6, (4,3)12.
So the Lean `PhiLemmaK K` (0-side only) needs K ≥ 5 on stored data ((3,4): 16−11); `PhiLemmaK 3` is REFUTED by
adv_sem_3_2_best (rl_no 4 < 5). Both-sides data are consistent with K = 3. Duality f ↦ ¬f(¬x) maps 1^w fixings
to 0^w fixings with identical rl_no (0 violations) — so a both-sides Lean Prop can be reduced to phi_restrict via duality.
(Helper's "n=2 needs growing K" concerns 2-key families, which PhiLemmaK does not cover: it requires ≥ 3 keys.)

## Changed statement: `PhiLemmaK` → `PhiLemmaK2`

- Old (`Phi.lean`, `PhiLemmaK K`): for every (n+1)-key sorter wire set there is a key σ whose 0^w fixing has `rlNo ≥ 4w − K`.
- New (`PhiDual.lean:236`, `PhiLemmaK2 K`): there is a key σ and a side c (0^w or, via duality, 1^w) with `rlSide ≥ 4w − K`.
- Why: the one-sided form is refuted by stored data at K = 3 (`adv_sem_3_2_best`: best 0-side value 4 < 5; see `data/keyfix/PHIK_ZERO.md`); 0-side data need K ≥ 5. Two-sided data are consistent with K = 3. `PhiLemmaK K → PhiLemmaK2 K` is proved, so the new hypothesis is weaker.
- Effect: `strictSeparation_of_phi_three` rests on a Prop refuted by data; use `strictSeparation_of_phi2_three`. Both `PhiLemmaK2 3` and `PhiBase2` remain open.
### PhiBase (PhiBase.lean) and PhiSepBase.lean
PROVED: `phiBound_two_outputs : PhiBound 2 w (2w)` (2w distinct non-trivial output classes). `phi_step_two` (top-bit-pair
restriction instance of phi_restrict_abs). CONDITIONAL on open `PhiKer3`: `phiBound_two_of_ker3 : PhiBound 2 w (3w−1)`.
FAILED: slope-4 base by peeling one bit pair — kernel is exactly 3 on opt_2_2, sa_2_3_b (Φ drops only 3; restricted family not optimal).
NEW: `strictSeparation_of_phi2_only` — StrictSeparation n w for all n ≥ 4, w ≥ 2, conditional ONLY on `PhiLemmaK2 3`
(uses the proved 2w base; PhiBase2 no longer needed).

## Rank measure D, layer axis (lead/two-key, 2026-12-15)

- PROVED (PhiLayerOut.lean): `layer_drop` — every n-key sorter family's D-drop (D = dim span(1,inputs,S) − (m+1)) under any layer
  restriction Z(j,c) is ≥ n−1 (output set alone, explicit 2n−1 independent kernel witnesses); `dDrop_mono` (subfamily ≤ family),
  `dBound_layers`: D ≥ (n−1)w. This is WEAKER than the proved class bound 2nw+n−3 (and than N ≥ nw); it is recorded as the first
  circuit-independent step in the rank measure, not as a size improvement.
- Numeric: best-layer D-drop = 4n−6 exactly (n=2..4) on 273+ circuits and under annealing; single layers as low as 1/3/10.
- Refuted routes to K_layer (∃ layer with D-drop ≥ 4n−6−K): averaging (circular), forced functions (only the output span is shared by
  all circuits), second-derivative tests (certify ≤ what S already contains). Needed: a circuit-dependent multiplicative-complexity
  bound of ≈ 3n−5 independent AND classes per layer beyond the outputs.
- New upper bounds (Lean, decide +kernel): sort(2,4) ≤ 24 (`NewUpper.sort24`), sort(3,3) ≤ 50 (`NewUpper.sort33`); annealed (unformalised):
  two keys 7w−4 for w = 3..6, (3,4) ≤ 72.
### PhiLemmaK2 3 is FALSE (PhiK2Small.lean) → width-thresholded restatement (PhiWidth.lean)
PROVED `not_phiLemmaK2_three` / `not_phiLemmaK2_of_le (K ≤ 3)`: 3 keys, w = 1 family
a01=x0⊕x1, a02=x0⊕x2, gg=a01∧a02, mj=gg⊕x0 (MAJ3), par=a01⊕x2, an=mj∧par, orr=mj∨par has rlSide = 0 for
every key and side (gg is the only non-output non-affine class and survives any single-variable fixing).
Stored families gave 2 at (3,1): stored data were not adversarial. So `strictSeparation_of_phi2_only`,
`sorter_ratio_of_phi2`, `strictSeparation_of_phi*_three` are VACUOUS.
Restated: OPEN `PhiLemmaK2W K w0` (lemma for w ≥ w0). CONDITIONAL: `strictSeparation_of_phiW` (n ≥ 4, w ≥ max 2 w0),
`sorter_ratio_of_phiW` (9/8, n ≥ 8, w ≥ max 3 w0). Whether gadgets of this type break it for every w is being tested.

## Changed statement: `PhiLemmaK2 3` is FALSE → `PhiLemmaK2W K w0`

- Old (`PhiDual.lean:236`): `PhiLemmaK2 K` for all n ≥ 2, w ≥ 1.
- Refuted in Lean: `not_phiLemmaK2_three`, `not_phiLemmaK2_of_le` (K ≤ 3) in `PhiK2Small.lean`. Counterexample at 3 keys, w = 1: the 7-gate sorter a01=x0⊕x1, a02=x0⊕x2, gg=a01∧a02, mj=gg⊕x0, par=a01⊕x2, an=mj∧par, orr=mj∨par has rlSide = 0 for every key and side.
- Consequence: `strictSeparation_of_phi2_only`, `sorter_ratio_of_phi2`, `strictSeparation_of_phi2_three`, `strictSeparation_of_phi_three` are vacuous (false hypothesis). Do not cite.
- New (`PhiWidth.lean:20`): `PhiLemmaK2W K w0` — same statement restricted to w ≥ w0. Open; untested against XOR-hiding gadgets at w ≥ 2. Conditional: `strictSeparation_of_phiW`, `sorter_ratio_of_phiW`.

## SIDE MODEL: AND-count (lead/two-key, 2026-12-15)

Old cost = all B2 gates (main statement, unchanged). New = number of AND-type gates (the 8 non-affine 2-input ops); XOR/XNOR/NOT/constants
free. Why: user-requested side model; XOR masking is free here so it cannot hide anything.
- PROVED (AndCount.lean): `andSize`, `andSize_le_size`, `dm_gateSet_le_andSize` (GF(2) rank of the gate span mod affine ≤ #AND),
  `sorts_andSize_ge`: every B2 sorter has ≥ (n−1)·w AND-type gates. Since size ≥ andSize this is also a (weak) B2 bound.
- Constructions (machine lead): AND checker (n−1)w + (n−2) (verified on all inputs at 6 cells; not optimal at w = 1), two-key sorter 2w−1.
- Exact MC by SAT (data/andcount/): check/sort (2,1) 1/1, (3,1) 1/2, (4,1) 3/4, (2,2) 2/3, (2,3) 3/{4,5}; (3,2) check 3–5, sort 4–9.
  So sort > check wherever both are exact except (2,1); rank and degree bounds alone give only (n−1)w = checker's w at n = 2 (no gap).
- B2 consequence: an AND-count bound can never give B2 separation (sorter MC ≈ 2w−1 per comparator < checker B2 4w−3 per comparator);
  B2 separation must count XOR-type gates.
### SIDE STATEMENT: NAND basis (SortVsCheck/Nand/)
Old = B2 basis (main statement, unchanged). New = NAND-only basis, all gates count. Why = user-requested side model.
PROVED: `StrictSeparationNand` def (Basis.lean:27); decide sanity (5-gate 2-key sorter, 2/6-gate checkers);
transfer `exists_b2_of_nand` (B2 size ≤ NAND size), `exists_nand_of_b2` (NAND ≤ 5·B2, N ≥ 1; XNOR = 5 NANDs);
`b2_sorter_lower_of_nand` (NAND sorter ≥ L ⇒ 5·B2 sorter ≥ L), `nand_sorter_lower_of_b2` (B2 lower bounds transfer unchanged);
`exists_checker_nand` (Checker.lean:133): NAND checker ≤ (n−1)(5w−3) + 2(n−2).
Consequence: a NAND ratio > 1 implies only B2 ratio > 1/5 — nothing for the main statement beyond constants.

### NAND reader-kill (data/nand/fanout/) — dead end for the width step
Readers per input bit: min 2 (1 in some optimal circuits: lone reader is NAND(x,x) = ¬x — the only way). Column-0 fixing
kills ≈ 2n direct readers + n outputs ≪ 5(n−1)+1; the measured M-drops (21–68) come mostly from cascades to atoms.
Open: bound the cascade (members whose column-0 restriction becomes an atom).
## `PhiLemmaK2W 3 2` refuted numerically (not in Lean); candidate is now `PhiLemmaK2W 3 3`

- Two-key lead, `data/twokey/theory/phik2_adv.md` (branch lead/two-key): a counting sorter at (3,2), 33 gates, has max over key and side of rlSide = 4 < 4w−3 = 5. Same at (5,2).
- The counting family grows like 2^(w+1), so it only wins at w ≤ 2. Best found at 3 keys: 0, 4, 9 for w = 1, 2, 3 (need 1, 5, 9).
- `PhiLemmaK2W 3 3` (w ≥ 3) is consistent with data, zero slack at (3,3), weak search; hybrid gadgets untested.
- Consequence if `PhiLemmaK2W 3 3` held: `strictSeparation_of_phiW` for n ≥ 4, w ≥ 3; `sorter_ratio_of_phiW` 9/8 for n ≥ 8, w ≥ 3.
## NAND two-key row: separation for all w ≥ 1 (Nand/TwoKeyNand.lean, 2026-12-15). PROVED

- Model: every gate a 2-input NAND (k8 lead's Nand/Basis, Transfer, Checker copied unchanged from lead/k8-column).
- Count `NF` = members of a NAND straight-line family (`NSL`) that are not atoms (constants, positive literals);
  complements are NOT identified (an inverter is a gate).
- `nf_step` (line 395): peeling the top bit pair x = a0, y = b0 := 0 kills ≥ 5: the outputs x∧y, x∨y (→ 0); two distinct
  non-constant inputs of those output gates (r∧s = ¬(x∧y), p∧q = ¬(x∨y), → 1); the first member not symmetric in
  (x, y), which reads x or y directly (→ 1). Key facts: a function constant on {x ≠ y} is symmetric (`sym_of_off`), so
  the AND-gate inputs differ from the non-symmetric member; the case analysis is `two_inputs`.
- `nf_base` (line 349): ≥ 4 (outputs + two inputs). `twoKeyNF_all`: NF ≥ 5w − 1.
- `nand_sorter_two_5w` (511): NAND sorters of two w-bit keys need ≥ 5w − 1 gates (w ≥ 1).
  `margin_nand_two` (529): every NAND sorter ≥ checker + 2 (checker `exists_checker_nand`, 5w − 3).
  `strictSeparationNand_two` (539): StrictSeparationNand 2 w for all w ≥ 1. Axioms: propext, Classical.choice, Quot.sound.
- Exact NAND data (SAT, data/nand2/nandsat.py): sorter(2,1) = 5, checker(2,1) = 2, checker(2,2) = 7, sorter(2,2) ≥ 12.

## PARKED: TwoKeyThinMaskedOpen (B2, two keys, 5 per layer)
- Data: no counterexample (1100 rows + 1100 masked rewrites); open case only at w = 2 in the data; 5th dead class has
  two shapes (data/parts/PARTS.md). "w ≥ 3 ⇒ |KSet| ≥ 4" not proved; SAT probe (data/parts/noK4.py) finds a 9-gate
  w = 2 sorter with KSet = {AND, OR, g} (so |KSet| = 3 is realised at optimal size); w = 3 runs timed out.
  Parked in favour of the NAND row.
### CONDITIONAL: long-key sorter bound (SortVsCheck/LongKey.lean)
Old = nothing for w >= log2 n beyond 2nw+n-3. New = OPEN Prop `LongKeySortBound κnum κden n0` (sorter >= κ n w ⌊log2 n⌋ for n >= n0, w >= ⌊log2 n⌋, B2).
Chosen κ = 2, n0 = 4: consistent with every stored upper bound (min over cells with w >= ⌊log2 n⌋ of best size/(n w ⌊log2 n⌋) is 2.8125 at (4,2); data/external/long_key_regime.md).
PROVED (conditional on the Prop): `longKey_ratio` (ratio >= κ log2 n / 4), `longKey_ratio_unbounded`, `Nand.longKey_ratio_nand` (5 instead of 4). Axioms: propext, Classical.choice, Quot.sound.
Not refuted, not proved; OAIExt (w^eta growth) neither proves nor contradicts it.

### NAND pair-restriction accounting (Nand/PairSplit.lean, data/nand/pairsplit_out.txt) — cannot beat the checker
PROVED: `nfb_step`, `twoKeyNFB_all`, `nand_sorter_two_both`: two-key NAND sorter families have ≥ 3w members depending on BOTH keys
(outputs x∧y, x∨y and a non-constant input of the AND output gate per peeled layer).
FAILED: disjointness of both-key sets across adjacent pairs is false in every measured circuit (outputs are shared:
key i's output is max of pair (i−1,i) and min of (i,i+1)); forced counts give ≈ 4w per key < checker 5w.
Data: optimal two-key sorters have far more both-key members than forced (w=2: 12–13 of 13), but only 3w is provable.

### NAND cascade (data/nand/CASCADE.md) — column-only conjecture FALSE
Conjecture "every NAND sorter has ≥ sort_NAND(n,1) members depending only on the top column" fails: netrip circuits have
only 6 (n=3), 10 (n=4), 18 (n=5) column-only members (< 5(n−1)+1); top outputs computed from mixed comparator signals.
Provable: n threshold outputs + their gate inputs (≈ 2n) — same as nandWidthStep_succ. Measured column drops 21/39/68
(n=3/4/5, w=2) ≈ 2n², but the deep cascade (semantically constant on col=0 without reading the column) has no proof handle.

## Per-key alive gates and NAND cascade (negative data)

- `data/machine/perkey_alive.md`: with all keys but one fixed to spread constants, every stored
  sorter family has >= c*w*log2 n alive gates per key (c grows with n), but the pairwise overlap
  |A_i ∩ A_j|/|A_i| rises with n (Batcher adjacent 0.38 at n=4 -> 0.92 at n=32). The data does
  not support "joint work saves at most a constant factor" in the alive-set form.
  Follow-up measurement: exclusive and charged counts.
- `data/nand/CASCADE.md`: "a NAND sorter contains >= sort_NAND(n,1) top-column-only members"
  is false on stored circuits (6/10/18 at n=3/4/5 vs 11/16/21). NAND width step has no
  concrete lemma to aim at.
- `Max.lean`: sorter >= MAX (`exists_max_of_sorter`), MAX >= (n-1)*w for fan-in 2. Weaker than
  the existing 2nw+n-3 sorter bound; useful only if a stronger MAX lower bound is found.

## Key-removal lemma for step 1 (open; four routes failed)

Target: in a sorter on n >= 3 keys, fixing one key (all-0 or all-1, adaptive) destroys
>= 5w-1 (NAND) / 4w-1 (B2) distinct non-atom functions. With the two-key base this gives
sorter >= 5nw - n - 5w + 1 > checker 5nw - n - 5w - 1 for all n, w.
Data (`data/nand/KEYKILL.md`, `data/twokey/theory/b2_keyfix.md`): holds with factor >= 2 on
every stored/annealed sorter (heuristic adversary). Provable part: w forced output deaths
(+ about w constant fan-ins). Missing: >= 3w-1 "reconvergent constant" deaths.
Failed routes:
- selector witnesses (`data/nand/SELECTOR.md`): only 10/12/9/12 selectors die; injective count 4-6.
- two partners: death in the restricted two-key world does not imply death in the full circuit.
- 3 -> 2 telescoping (k2 lead): "depends on key 3 on a slice" does not imply "dies when key 3 fixed".
- layer peel at n = 3: about 8 forced deaths per layer vs 10 needed.
- MAX (`data/max/MAX.md`): MAX is not larger than the checker at small cells; key-fix kill 1-3.
NAND two-key step 6 (ratio 6/5): parked; hard case = top bits read only by NAND(x,y), ¬x, ¬y.
### NAND key removal under n ≥ 4, 2^w ≥ n: selector / two-partner ideas (data/nand/SELECTOR.md) — neither works
Selectors: plentiful (21–47) but few die (10/12/9/12 < 5w−1 at w=3); max injective (block,bit)→dying member 4–6 < nw.
Two partners: true implication is one-way (death in S|ρ ⇒ death in two-key world); k-dependent members mostly SURVIVE
(worst pair: 0 die; two partners at n=4: 1–4 die vs 9/14). Empirical (unproved): dying ⊆ ∪_{i,σ} A_{i,σ}.
MAX (data/max/MAX.md): not a separation route; key-fix kills in optimal MAX circuits 0–3.

## PARKED: NAND two-key step 6 (2026-12-15)
- Data (data/nand2/kill6_*, 893 verified NAND sorters): min top-layer kill 7 (w=2), 9 (w=3,4), 10 (w=5); interior ≥ 11;
  NAND sorter(2,2) = 13 (SAT, 12 UNSAT). SAT "≤ 5 deaths" at w=2: UNSAT for 13, 14 gates.
- Candidate 6th deaths under the 00 peel: a further direct reader of x/y; a reader of T_min/T_max; a complementary-pair gate
  NAND(u, NAND(u,d)) with d → 1. Every collected circuit has one.
- Hard case (no proof): x, y read only by NAND(x,y), ¬x, ¬y; T's unread; order information only through readers of ¬x, ¬y,
  which become inverters under 00. The 11 peel kills them but has no clean general count in NAND (no complement duality).
- Parked by coordinator in favour of separation everywhere (NAND n = 3 → 2 step: target sorter(3,w) ≥ 10w − 2).

## Per-bit key removal deaths (NAND, D1–D5), k2 lead

Task: bit-by-bit key removal x = x_{k,j} := 0 with the prefix of key k already 0. Target was 5 deaths per bit (D1–D5).
- Proved in `Nand/PerBit.lean`:
  - `three_deaths` and `nf_perbit_three`: NF drops by ≥ 3. Hypotheses: a non-atom member mo ≤ x, and every x-flip changes some member.
    The deaths are D1 (= mo) plus either D2/D3 (both inputs of mo's gate), or the inverter input t plus a third member (via `agree`).
  - `NF_image_merge`: merge-aware counting.
- Fails: 3 is attained by real 3-key sorters at w = 1, 2, 3 (`data/perbit/PERBIT.md`). So D4 and D5 cannot both be atom deaths.
  The dead-reader consumer merge brings the worst pool cases only to 4. The total NF drop with merges is ≥ 5 in every pool case.
- Not a statement change: these are new side lemmas.
- Plugged into k8's interface (`Nand/PerBitKill.lean`), all proved:
  - `nandBitKill_three : NandBitKill (fun _ _ => 3) 0`, for every n ≥ 2 (≥ 3 keys) and every w.
  - `nandFamBound_three_bits`: adding a key costs 3w.
  - `nand_sorter_perbit`: every NAND sorter with n ≥ 2, w ≥ 1 has ≥ 3nw − w − 1 gates. The old general bound was 2nw + n − 3. At (4,8): 87 vs 71.
- `three_deaths` hypothesis changed (same commit series, before anyone used it).
  - Old: every x-flip changes some member.
  - New: one point with x = 1, mo = 0 where some wire other than x changes. This is weaker, so the lemma is stronger.
  - Why: easier to discharge from IsSort (bit j of the second output key at the point "key 0 zero, other keys all ones").

### NAND forced 4th per-bit death (Nand/PerBit4.lean, data/nand/bitkill4/) — partial
PROVED `nf_perbit_four_distinct`: if the min-output gate is NAND(u,v) with u ≠ v distinct non-atoms, 4 members die.
FAILED in the inverter case (mo = ¬c): only {mo, c, first dead reader d} forced; 3-key counterexample mm_anneal_key_loose
(key 2, j=0) has exactly 3 deaths + 6 merges (NAND-XOR pattern merges, not forced in general).
Data: |R| ≥ 3 (members dying to constant 1) on all 673 instances with ≥ 4 keys (fails only at 3 keys); "a consumer of a
dead-to-1 member other than f0 dies or merges" 0 failures — unproved (consumer NAND(d,k) → ¬k need not merge).
Bucket sorters (BITKILL_BUCKET.md): last-bit kill ≥ 5 in NAND (B2's 3 does not carry over); c5 consistent everywhere.

### NAND inverter case with a 4th key (data/nand/inverter/) — no proof; deaths alone cannot work
The two-conduit argument (if R = {c, d}, every member depends on t only through c, d) gives NO contradiction for any
number of keys: on {t=1, mo=0} only d = 0 is required. Explicit 4-key 1-bit sorter families (ce2.py, ce3.py) with
exactly 3 deaths (mo, c, d) exist; their total M drop is still ≥ 6 (merges). Consumer analysis: first reader g of
{mo,c,d}: dies unless g = NAND(c or d, y) with y t-free, which becomes ¬y — a merge iff ¬y is already a member.
Conclusion: the per-bit step needs a merge-forcing (or global accounting) argument; k2 lead's data: M drop ≥ 5 always.
Adaptive-key framework added (Nand/AdaptKey.lean).

## Row n = 3 sorter side: L8Theta narrowed (k2 lead, 2026-12-15)
- PROVED: `Theta.theta0_and_eight` (Cell33ThetaM.lean:439).
  - Hypotheses: THETA0 (every top has a singleton XOR reader) and an AND/OR-type first top output.
  - Conclusion: eight non-new indices under Z(0,c) for some c.
  - Paper argument: data/cell33/EIGHT.md sections 6 and 8 (independently refereed).
- PROVED: `l8Theta_of_rest : L8Rest → L8Theta` (Cell33EightRest.lean:49), so `widthStep_three_eight_of_rest : ThinMaskedOpen3 → L8Rest → WidthStep 3 8`.
- Statement change (narrowing, not weakening). The open `L8Theta` is now implied by the strictly smaller open index-level `L8Rest` (Cell33EightRest.lean:28), which covers only THETA1 and THETA0 with a non-AND/OR first output. Nothing previously proved changes.
- Still open for WidthStep 3 8: `ThinMaskedOpen3` and `L8Rest`.
### NAND inverter case: merge classification (data/nand/inverter/inv1..4.py, an4p.py, *_live.py) — no forced statement found
All real circuits (an4 corpus, (4,1),(4,2),(4,3),(5,2),(5,3); 92/232/348/80/105 instance (circuit,key,bit)) are inverter-case,
have >= 5 deaths (>= 6 at (5,3)), total drop >= 5/5/8/6/10. Merges: roots = groups whose members are not explained by equal
input images; a root group contains a consumer of a dead-to-1 wire (NAND(dead,y) -> not y) in 80-100% of cases, but only
~35% (4,1) / ~0.5% (4,2),(4,3) / 0% (5,x) of instances have all such consumers merged: "not y is already a member" is NOT
forced. Abstract family S = {not y, c = NAND(x,y), mo = NAND(c,c), d = NAND(x, not y)} meets every hypothesis of
three_deaths/four_or_inverter (witness x=1,y=0, wire d) with drop exactly 3, so any proof needs sorter semantics beyond PerBit.
SAT (dropsat.py) for a drop<=3 4-key 1-bit family is out of reach (K=25 weak bound already 84 s). ce2/ce3 restricted to live gates: drop 6-10, ce3 minimum 7 (3-4 deaths).
- Later the same day: all of THETA0 is PROVED.
  - `Theta.theta0_eight` (Cell33ThetaO.lean:484) covers every type of first top output. The XOR type is `theta0_xor_eight`; the paper argument is EIGHT.md section 9, refereed.
  - Further narrowing: `L8Rest` follows from the open `L8Rest1` (THETA1 only, Cell33EightRest.lean:52).
  - `widthStep_three_eight_of_rest1 : ThinMaskedOpen3 → L8Rest1 → WidthStep 3 8` (:115).
- THETA1 is impossible (`Theta.not_AO`, Cell33EightRest.lean:66).
  - If a top t0 is read only by the AND and the OR output, then at points where the other two tops differ no member depends on t0 (induction over the derivation). But the median output equals t0 there.
  - Hence `L8Rest1` holds vacuously (`l8Rest1`, :108), and **`L8Theta` is a theorem** (`l8Theta`, :173).
  - `widthStep_three_eight_of_thin : ThinMaskedOpen3 → WidthStep 3 8` (:176) and `strictSeparation_three_all_of_thin` (:181).
  - B2 separation for n = 3 at every width ≥ 2 now depends only on `ThinMaskedOpen3`.
  - The earlier `theta1` (7 kills, Cell33ThetaJ.lean) is consistent with this; its case is simply empty.

## ThinMaskedOpen3 is false; corrected to ThinMaskedOpen3S (Cell33ThinFix.lean)

- Old: `ThinMaskedOpen3` (Cell33Eight.lean), with the k8 refinements `IsolatedMaskOpen` and
  `IsolatedMaskXorOpen`.
- Counterexample (helper H3, verified independently): the mux lift of `layermenu/bzfam/sorter_3_3_1`,
  `data/isomask_h3/lift_3_3_1_i0.json` (1317 gates, w=3). It sorts. With i=0, t in {3,6}, XOR mask,
  KSet card 3, fixing both other tops kills only 4 (needs 5). Its single-fixing kill at top_0 is 657.
  Also refuted earlier: `IsolatedMaskImpossible` (H4 families, data/isomask/H4_*.json).
- New: `ThinMaskedOpen3S` = `ThinMaskedOpen3` + `NoKill4 S` (no single top fixing kills >= 4).
- Why this is not a weakening of the goal: `peel_eight_of` reaches the ThinMasked branch only when
  `NoKill4 S` holds (the kill >= 4 case is `claimB8_kill`). Proved: `thinS_of_thin`,
  `widthStep_three_eight_of_thinS : ThinMaskedOpen3S -> WidthStep 3 8`,
  `strictSeparation_three_all_of_thinS`. The H3 family violates `NoKill4`, so it is not a
  counterexample to `ThinMaskedOpen3S`.
- Added (coordinator request): `ThinMaskedSmall` = `ThinMaskedOpen3S` + `1 ≤ w` + `N S < 8(w+2) - 4`,
  the smallness a minimal counterexample to the chain `SortFamBound 3 w (8w-4)` supplies. Proved:
  `small_of_thinS`, `widthStep3Lin_of_small : ThinMaskedSmall → WidthStep3Lin`,
  `strictSeparation_three_all_of_small`, `strictSeparation_all_of_strong_small`,
  `strictSeparation_of_lin_four_small`. Note that `WidthStep3Lin` is the chain step only (base bound
  `8w-4`), not `WidthStep 3 8` for every base bound `B`. It is all the separation results use.
- Docstrings of `ThinMaskedOpen3` and of every theorem taking it (Cell33Eight, Cell33EightRest,
  KeyStep) now say FALSE / vacuous.

## 2026-12-15 — Additive target 2nw + c·n·log2 n (user proposal), not reached

Target: sorter ≥ 2nw + c·n·log2 n with explicit c > 2, which separates for log2 n ≤ w < (c/2)·log2 n.
Result (two-key lead, argued from existing results): no n·log n term is provable now, even c < 2.
Sorting n bits is Θ(n), so slices are linear; steering signals are not forced; moving and ranking
cannot be added because one restriction cannot keep both costly, and XOR masking hides ranking in
data gates. At w ≈ log2 n the target equals "more than 4 gates per key bit", the same hurdle as the
main row. Also recorded: the user's width/information framing (n·log n order bits × w) reduces to
the no-sharing claim. See `OBSTACLES.md` O1d, O2, O3, O4.
