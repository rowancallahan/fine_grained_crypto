# Two-key searches at width 3: TwoKeyTopSix adversary and the SORT(2,3) ≥ 16 seed

All solver results here are uncertified (CaDiCaL 1.5.3 via pysat). A cube is UNSAT only if its solve finished; a 30 s timeout means unknown, and the cube is split.

## Set-up (`twokey6/cube2.py`, `twokey6/verify2.py`)

**Encoding**
- `lib.synth` from `crazy/lib.py`: normal gates (f(0,0) = 0, 5 non-degenerate ops), outputs up to complement. This is the same as B2 circuit size.
- The adversary constraint is `extra` from `adv2.py`, executed from that file unchanged. Both top ties (a_top = b_top = c, c ∈ {0,1}) must keep ≥ r − K distinct non-trivial classes.
- In `adv` mode the gates are distinct and all used, so N = r, and SAT ⇔ both top-tie kills ≤ K.

**Cubing**
- Adaptive cubes on gate prefixes (pair, then op), the same loop as `toptie/adv_tie.py`.
- Symmetry breaking: key swap (input i ↔ i⊕1). The first-gate cube is kept only if it is ≤ its swap image.
  - This is sound: the spec (min, max) and both ties are invariant under the swap, and the swap keeps gate order.

**Verification and tests**
- `verify2.py` truth-table-checks a gate list (sorter outputs up to complement) and recomputes the kills with `tk.py`.
- Width-2 runs reproduce the known values:
  - seed r=8 UNSAT (48 s), r=9 SAT;
  - adversary r=9, K=5 SAT (105 s), verified: top-tie kills [5, 5], 9 classes.

## What a result would and would not prove

**Adversary (r = 17, 18, 19; K = 5)**
- SAT gives a two-key 3-bit sorter with both top ties killing ≤ 5.
  - A minimal circuit's family is an SL family with N = r, so it would be a counterexample to "the top tie at width 3 kills ≥ 6".
  - Note: Lean `TwoKeyTopSix` is stated for width w+2 ≥ 4. A width-3 SAT would not refute it as stated; it would refute the width-3 step only.
- UNSAT at r means: no used-and-distinct circuit of exactly r gates has both kills ≤ 5.
  - Removing an unused class never raises the kill. So any counterexample family reduces to a used/distinct circuit of some size r' ≥ 17.
  - UNSAT at 17–19 therefore covers only r' ∈ {17, 18, 19}, not all families.

**Seed (r = 15, padding allowed)**
- `used=False, distinct=False`, so one r=15 run covers every circuit of ≤ 15 gates.
- UNSAT would give B2 circuit size of SORT(2,3) ≥ 16 (uncertified).
- **Transfer to `TwoKeySeed16 = SortFamBound 2 3 16`** (paper argument, not in Lean): take an SL family S with N(S) = N that contains the sorter wires.
  - Take the first-inserted element of each non-trivial class.
  - Its two inputs are atoms, trivial elements (atom or constant up to complement, free), or elements of earlier classes. Those are available up to complement, and a complement is absorbed into the op.
  - This gives a B2 circuit with N gates computing every output up to complement, so N ≥ 16.
- **It would not give a Lean proof.** The UNSAT is an uncertified solver claim (no DRAT check), and it cannot enter Lean without `native_decide`. The transfer lemma (SL family ⇒ circuit of N gates) is also not formalised.

## Seed retarget (2026-12-20 ~22:45): `piece_seed14 = SortFamBound 2 3 14`
- Proved already: 12, from `sort22_N8` (8) plus 4 for the step. So only family sizes 12 and 13 need excluding.
- One run, seed r=13 with padding, covers every circuit of ≤ 13 gates. By the transfer argument above it therefore covers every SL family with N ≤ 13. UNSAT at r=13 ⇒ `SortFamBound 2 3 14` (uncertified + paper transfer).
- **What a Lean certificate would need:**
  - (a) The transfer lemma SL family → B2 circuit of N gates, or a family-level search directly over SL steps.
  - (b) A kernel-checkable refutation of all ≤ 13-gate circuits on 64-row truth tables.
    - `sort22_N8` did (b) on 16-row tables, using restriction rigidity plus an exhaustive gate-list search under `decide +kernel`.
    - At 6 inputs, the unpruned space is far beyond kernel `decide`. A Lean proof would need the same structural pruning as `sort22_N8`:
      - for N ≤ 13, the proved top-tie kill ≥ 4 leaves a residual width-2 sorter family with ≤ 9 classes, i.e. N ∈ {8, 9} by `sort22_N8`;
      - then a kernel enumeration of those residual families (`Sort22c` did this for ≤ 4-class restrictions), plus a proof that no 13-class family lifts to them with kill 4 or 5.
      - Not attempted; the list of 8- and 9-class SORT(2,2) families has not been enumerated; its size is unknown.
    - Alternatively, a DRAT/LRAT proof checked by a verified checker in Lean (none in this repo).
- **Mode `exact` replaces padding.** Every minimal circuit has distinct, non-trivial, all-used gates. A family with N ≤ 13 classes gives such a circuit with r' ≤ 13 gates, and r' ≥ 12 by the proved bound. So UNSAT for `exact` at r = 12 and at r = 13 together ⇒ `SortFamBound 2 3 14` (uncertified + paper transfer).
  - Tested at width 2: r=8 UNSAT (57 s), r=9 SAT.
- Equivalent route (step 3 → 2 kills ≥ 6, so N(3) ≥ 8 + 6): this is the adversary below. Adversary UNSAT at r = 12, 13 would also be needed for that route; the seed run already covers those sizes.

## Runs

### Session 1 (started 2026-12-20 ~22:40 UTC; 4 jobs in parallel, NW=1 each, TL=30 s, budget 6900 s)

| job | log |
|---|---|
| adv r=17 K=5 | `twokey6/cube_logs/s1_adv_3_17_5.*` |
| adv r=18 K=5 | `twokey6/cube_logs/s1_adv_3_18_5.*` |
| adv r=19 K=5 | `twokey6/cube_logs/s1_adv_3_19_5.*` |
| seed r=15 | stopped ~22:45 after retarget: 95 UNSAT cubes, 284 open; the traceback in `.out` is from the kill |
| seed r=13, padded (~22:47–22:55) | replaced by `exact` (too slow: 1 UNSAT, 97 open) |
| exact r=12 (from ~22:56) | `twokey6/cube_logs/s1_exact_3_12.*` |
| exact r=13 (from ~22:56) | `twokey6/cube_logs/s1_exact_3_13.*` |

Results: all stopped ~23:40 UTC on a coordinator retarget (SIGTERM; open lists written). **No SAT anywhere.** All INCOMPLETE.

| job | UNSAT cubes | splits | open cubes | time |
|---|---|---|---|---|
| adv r=17 K=5 | 463 | 24 | 263 | 4302 s |
| adv r=18 K=5 | 529 | 25 | 266 | 4302 s |
| adv r=19 K=5 | 734 | 31 | 554 | 4302 s |
| exact r=12 | 524 | 25 | 110 | 2923 s |
| exact r=13 | 569 | 25 | 133 | 2923 s |

Open lists: `twokey6/cube_logs/s1_*.jsonl.open.json`; resume with `RESUME=<file>`. Status: unknown (incomplete) for all.
