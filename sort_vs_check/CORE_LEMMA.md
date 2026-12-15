# The one core lemma: levels of a bit-serial function cannot share

Status: CONJECTURE (not proved, not assumed anywhere). Written 2026-12-15 after every route stopped at the same place.

## Statement (plain)

Comparison, checking and sorting are all *bit-serial*: read the keys one bit level at a time from the top; a small state (who is tied with whom, who is ahead) is passed down; each level runs the same small gadget g on (this level's bits, state).

**Chain additivity (CA).** For such a chain F_w = g(level w bits, F_{w-1}),
C(F_w) >= C(F_{w-1}) + C(g),
where C is B2 circuit size and C(g) is the cost of one level with the incoming state as free inputs (minimised over state encodings).
In words: w levels cost w gadgets. Levels cannot share gates.

It is false for arbitrary g (direct sum fails in general: Uhlig, Paul). The conjecture is for the specific gadgets below.

## Every open item is an instance

| Open item | Gadget g | C(g) | CA gives | Proved today |
|---|---|---|---|---|
| One comparison (`TwoKeyCheckerTarget`) | majority(not a, b, t) | 4 | 4w-3, exact | 2w-1 |
| Two comparisons sharing a key (`TwoCmpNoShareStrongOpen 0`) | two majorities | 8 | 8w-6 | 3w-2 |
| ~~Three-key checker lower bound~~ **REFUTED** (k2 lead): not a chain instance (its output is an AND of the state); CA with 8 per level is false, since CHECK(3,1) = 3 and CHECK(3,2) ≤ 9 < 11 (`not_CA_check`, CoreLemma.lean) | two majorities, AND at the end | 8 | ~~8w-5~~ | 3w-1 |
| Three-key sorter (`MuxLowerOpen`, `AndTightImpossible`, `XorTightImpossible`) | one sorter level with tie state | 21 in the best circuit; need > 8 | separation at every width | 7 per level |
| n keys, fixed n | level gadget g_n | need > 4n-4 | separation for all w | 2n per level |
| Tag reduction | ~~consumes the checker row~~ (refuted); corrected: TAG + a 4-gate decoder gives pair(w) ≤ SORT(3,w+2) + 4, so CA(pair) gives sorter ≥ 8W − 26 | - | 8W − 26, below the checker's 8W − 5: no separation | switched off |

Solver data agrees with CA wherever it is exact: comparison 1, 5, 9 at w = 1, 2, 3; shared-key pair 2, 10 at w = 1, 2. **Exception: the checker (3, then ≤ 9) refutes CA(checker, 8).**

**Corrections (k2 lead, 2026-12-15).**
- CA is a statement about the JOB, not the gadget: `ChainAdditive R c` (Lean, CoreLemma.lean).
- The sorter is a transducer with outputs at every level, not a chain whose output is the final state. The Lean form handles this.
- C(g) must be minimised over the state encodings on BOTH sides of a level, since a circuit may re-encode the state from level to level. For comparison (1-bit state) this makes no difference.
- Exact gadget costs: MAJ(¬a,b,t) = 4 (SAT: 3 UNSAT); pair = 8 (SAT: 7 UNSAT).
- "Three-key checker 8 per level" is the upper-bound slope only; at w = 2 the checker costs ≤ 9.
- CA(sort, 8) gives StrictSeparation 3 w directly (circuit size). It does not give the family-level `MuxLowerOpen`.

## Why the proofs stop here

Gate elimination kills the gates that *read* a level's bits: about 1 per input bit (2 with care). CA needs the gadget's full cost, 2 to 7 per input bit. Every dead end in OBSTACLES.md (O1) is this gap.

## What CA does not give

Growth in n. CA turns SORT(n,w) into w * C(g_n), so growth needs C(g_n) >= c * n log n for a single fixed gadget: a superlinear bound for an explicit function, beyond known methods. That is `M5GrowthOpen`.

## Broader reach

Same statement for any carry chain: adders (full-adder chain), counters, any finite-state transducer unrolled over w steps. To be checked against the literature before claiming anything: whether the exact B2 cost of addition or comparison is known.

## Work plan

1. Lean: `ChainAdditive g` as a named Prop; prove CA(majority) -> `TwoKeyCheckerTarget`, CA(pair) -> `TwoCmpNoShareStrongOpen 0`, CA(three-key level) -> `MuxLowerOpen`.
2. Solver: look for counterexamples on tiny gadgets, to find the right hypothesis on g.
3. Literature: exact complexity of comparison/addition in B2; composition lower bounds for size.

## The lemma in pieces (2026-12-15, later)

Split by how many gates per input bit each piece needs. Gate elimination today gives about 1 (essential variables), 2 in special cases.

| Piece | Statement | Needs (gates per input bit) | Status |
|---|---|---|---|
| A0 | one comparison >= 4w-3 without XOR gates (U2 basis) | 2 | textbook exercise (Wegener Ch. 5 Ex. 14 per LITERATURE.md 1.1); not yet in Lean |
| A | one comparison >= 4w-3 in B2 (`TwoKeyCheckerTarget`) | 2 | OPEN. Textbook gives only 2w-1 in B2. Exact at w = 1, 2 (Lean), 3 (solver) |
| A' | k disjoint comparisons >= k(4w-3) - ck (`CmpDirectSumOpen`) | 2 | OPEN; follows from any proof of A that is a per-variable elimination |
| B | shared key: {[a<=b],[b<=c]} >= 8w-6; three-key checker >= 8w-5 | 2.67 | OPEN; needs the shared key's bits to cost 4 each |
| C | three-key sorter level > 8 (`MuxLowerOpen`) | 2.67 (have 2.33) | OPEN; AND half reduced to `TightAndPrivateForced`, XOR half open |
| D | n-key level > 4n-4 | > 4 | OPEN; above all known explicit bounds (about 3.1) |
| E | growth in n | superlinear gadget bound | OPEN (`M5GrowthOpen`) |

Why plain Schnorr (2n-3 for functions where every pair of variables has >= 3 subfunctions) does not give A:
the property is not preserved under restriction. After a_i and a_j are fixed to 1 at the two top free levels,
the pair (b_i, b_j) has only 2 subfunctions (the function is an AND in those bits), and the circuit chooses which pair the top gate reads.
(My own check, not verified by a lead.)

Order of attack: A0 (should be routine) -> A (the smallest real instance) -> B -> C. D and E are out of reach of current methods.
