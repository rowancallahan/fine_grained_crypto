# Chain additivity (CA) tests — machine lead

Solver: `chain_core.py` (exact B2 minimum, outputs up to complement, ascending sizes, 300–600 s per size). Driver for named gadgets: `chain_test.py`; enumeration of all 3-input gadgets: `chain_enum.py`. Chains: L levels, free initial state, output = final state (plus any per-level outputs).

## Named gadgets: costs for L = 1, 2, 3 levels against L·C(g)
| gadget | L=1 | L=2 | L=3 |
|---|---|---|---|
| comparison majority(¬a, b, t) | 4 | **8** | ≥ 8 (timed out at 600 s) |
| full adder (state carry, per-level sum output) | 5 | ≥ 9 (timed out) | ≥ 10 (timed out) |
| xor chain | 1 | 2 | 3 |
| and chain | 1 | 2 | 3 |
| shared-key pair (two majorities) | not run | | |

## All 3-input gadgets g(a,b,t) → t′ depending on all three inputs
There are 15 classes up to negating inputs or the output and swapping a, b. 11 were done before the pause:
- 00000001, 00000110, 00000111, 00010100, 00010101: C(g) = 2, chain costs 4 and 6. Exactly additive.
- 00010110, 00010111: C(g) = 4, chain2 = 8 (additive). chain3 ≥ 8 (timed out).
- 00011000, 00011001, 00011011, 00011100: C(g) = 3, chain2 = 6 (additive). chain3 ≥ 8 (timed out).

**No counterexample found:** every chain decided so far costs exactly L·C(g).

## Where I stopped / next step (paused 2026-12-16 by direction)
- All solver runs stopped. The enumeration was stopped at 11 of 15 gadget classes.
- Next:
  1. Finish the remaining 4 classes at L = 2 (fast).
  2. Run the shared-key pair at L = 2 (8 inputs).
  3. Look for non-additive gadgets among 4-input gadgets with 2 state bits, where Uhlig/Paul-type direct-sum failure could appear.
  4. Characterise the additive gadgets. Hypothesis: a gadget is additive when the state enters every output non-degenerately.
