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
| Three-key checker lower bound | two majorities, AND at the end | 8 | 8w-5, exact | 3w-1 |
| Three-key sorter (`MuxLowerOpen`, `AndTightImpossible`, `XorTightImpossible`) | one sorter level with tie state | 21 in the best circuit; need > 8 | separation at every width | 7 per level |
| n keys, fixed n | level gadget g_n | need > 4n-4 | separation for all w | 2n per level |
| Tag reduction | consumes the checker row | - | sorter >= 8W-23 for three keys | switched off |

Solver data agrees with CA wherever it is exact: comparison 1, 5, 9 at w = 1, 2, 3; shared-key pair 2, 10 at w = 1, 2.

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
