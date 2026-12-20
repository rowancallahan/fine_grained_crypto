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

## Runs

### Session 1 (started 2026-12-20 ~22:40 UTC; 4 jobs in parallel, NW=1 each, TL=30 s, budget 6900 s)

| job | log |
|---|---|
| adv r=17 K=5 | `twokey6/cube_logs/s1_adv_3_17_5.*` |
| adv r=18 K=5 | `twokey6/cube_logs/s1_adv_3_18_5.*` |
| adv r=19 K=5 | `twokey6/cube_logs/s1_adv_3_19_5.*` |
| seed r=15 | `twokey6/cube_logs/s1_seed_3_15.*` |

Results: pending.
