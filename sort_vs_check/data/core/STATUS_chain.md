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

## 2026-12-20 — resumed. Priority: the three-key sorter level gadget ("middle of a long key")
Gadget:
- One MSB-first level of the 3-key sorter: inputs are this level's bits (a, b, c) plus the incoming order state; outputs are the 3 sorted bits at this level, plus the outgoing state.
- The state is the weak order of the prefixes, 13 states.
- Care rows: valid states only.

Scripts:
- `gadget3.py`: fixed encodings, using `chain_core.mincost_rows` with don't-cares.
- `gadget3_free.py`: the solver picks ANY injective k-bit encoding of the 13 states, so UNSAT is a lower bound over all such encodings.
- Each line: ascending sizes, per-size cap 300–1800 s; "≥ s" means sizes < s are UNSAT and s timed out.

| encoding | part | result so far |
|---|---|---|
| E1: per pair (L_ij, G_ij), 6 bits, 00 = tied | sorted outputs only | **≥ 10** (UNSAT at 9 in 1619 s; 10 timed out at 1800 s) |
| E1 | next state only | **≥ 11** (UNSAT at 10 in 73 s; 11 timed out at 900 s) |
| E1 | outputs + next state | ≥ 11 (from the next-state part) |
| E2: per pair (tied flag, direction; direction don't-care when tied), 6 bits | sorted outputs only | **≥ 9** (UNSAT at 8 in 220 s; 9 timed out at 900 s) |
| **free encoding, k = 4 bits (any injective code)** | sorted outputs only | **≥ 8** (UNSAT at 7 in 43 s; 8 timed out at 900 s) |

Comparison: the checker's per-level cost is 8 (two comparison majorities), and the best known sorters spend about 21 per level.

Interim reading:
- In the natural pairwise encodings, the output part of one sorter level alone already costs MORE than 8 (≥ 9), and the next-state part alone costs ≥ 11.
- Over all 4-bit encodings, the output part costs at least 8, so far.
- So far, per level, sorting in the middle of a long key is above the checker in every encoding tried.
- Caveat: a real circuit need not have a clean level cut. Levels can share gates (chain additivity is the open lemma), and the cut can carry more than the state.

Final (2026-12-20 ~11:00), all runs done:
- E1 output part ≥ 10, next-state part ≥ 11, so the whole E1 level gadget is ≥ 11.
- E2 output part ≥ 9.
- Free 4-bit encoding, output part: ≥ 8.

So in every fixed encoding tried, one sorter level costs strictly more than the checker's 8. Over arbitrary 4-bit encodings, only ≥ 8 is shown, so "> 8 for every encoding" is NOT established.

## R2: G_key (one live key c against a free pair a,b) — interim

Model (`gkey_sat.py`): real inputs are the w bits of c; any function of (a,b) is free
(each gate's second input may be a fresh free function F(a,b)); the 3w sorted output
bits must be gates up to complement. Normal, nondegenerate, all-gates-used WLOG.

Soundness of SORT(3,w) >= G_key(w): take any B2 sorter. Call a gate c-dependent if
its function depends on some c bit. Each c-dependent gate's inputs are c bits,
earlier c-dependent gates, or c-independent gates/inputs — the latter compute
functions of (a,b) only, which the model gives for free. Every sorted output bit
depends on c (fix a,b and vary c), so all outputs are c-dependent gates (or c
literals up to polarity, which the model also allows). Restricting to the
c-dependent gates is a G_key circuit, so SORT >= G_key. Nothing else is free:
the a,b-only gates are dropped, not used to hide c-work. The bound discards all
a/b cost, so it can only be close to tight if the c-cone is the expensive part.

Results:
- G_key(1) = 4 (3 UNSAT, 4 SAT).
- G_key(2) >= 10: G <= 8 UNSAT; G = 9 UNSAT in all 3 cubes on gate 0's input
  option ((c0,c1), (c0,F), (c1,F)): 51 s, 380 s, 82 s. G = 10 timed out (3600 s)
  in every cube. No upper bound yet: G = 12 timed out at 3600 s without a model.
- Running: w=2 at G=14, 16 (upper bound), w=3 lower bound from G=10.

Slope vs 8: increments so far 4 -> >=10 (>= 6). The checker per key is 4w-3+1;
for SORT(3,w) to beat CHECK(3,w) = 8w-5 via this bound alone, G_key must exceed
8w-5: w=1 4 > 3 yes; w=2 need >= 12, have >= 10 only. Not shown that the slope
reaches 8; with G_key(2) <= 11 it would not.
- Upper bound (unverified run): w=2 SAT at G=14 (454 s) and G=16; w=3 G=10 timed out
  (lower bound only 10, trivial). `gkey_sat.py` now decodes every SAT model and re-simulates
  it with asserts; re-running G=14 (verify), G=13, and w=3 G=24 for an upper bound.

### R2 final

- **G_key(2) in [10, 14].** Lower: G<=9 UNSAT (9 in 3 cubes). Upper: a 14-gate circuit,
  decoded and re-simulated on all 64 rows with asserts (`gkv_2_14.log`, 440 s). G=13 and
  G=10..12 timed out (3600 s), so 10..13 are open. (Log lines "RESULT >= 13" / ">= 24"
  after a timeout at the starting G are NOT lower bounds; they only mean "unknown".)
- **G_key(3) >= 11** (argument, no SAT): set the low bits of a, b, c to 0. The low output
  bits become constant, the rest is the w=2 problem, every free function stays free, and
  each gate reading c's low bit becomes a function of one wire or of (a,b) only, so it
  can be removed. At least one gate reads that bit. So G_key(w+1) >= G_key(w)+1.
  SAT: w=3 G=10 timed out, G=24 timed out without a model; no upper bound.
- **Slope.** G_key(1)=4, G_key(2) in [10,14]: step 6..10. Whether the slope reaches 8 per
  level is not decided: it does iff G_key(2) >= 12, and 12, 13 are exactly the open sizes.
  The proven per-level step is only +1 (above), plus the w=1 -> 2 step of >= 6.
  To beat CHECK(3,w)=8w-5 by this bound alone needs G_key(w) >= 8w-4.
- **Soundness of SORT >= G_key:** holds as stated above. Free = every function of (a,b)
  only; c bits and c-dependent gates are charged. Sorted outputs never equal a c literal
  or an (a,b)-function, so all outputs are charged gates.
