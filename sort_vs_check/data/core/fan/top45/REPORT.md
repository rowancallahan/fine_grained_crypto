# top45: the top-first exact cases `TopSeq 4/5`, `TopSeq3 4/5` — REFUTED, together with `TopBlock2` and `TopBlock3`

## Result (Lean-accepted, kernel-checked)
File: `/tmp/claude-0/s/060627261387/scratchpad/fan/top45/HiddenRefute.lean`
(`import SortVsCheck`; compiled with `lake env lean` in mainwt, about 20 s, peak 3 GB; no `sorry`,
no `axiom`, no `native_decide`; every theorem below prints `[propext, Classical.choice, Quot.sound]`).

| theorem | statement |
|---|---|
| `not_topBlock2` | `¬ TopBlock2` |
| `not_topBlock3` | `¬ TopBlock3` |
| `not_topSeq4`, `not_topSeq5` | `¬ TopSeq 4`, `¬ TopSeq 5` |
| `not_topSeq3_4`, `not_topSeq3_5` | `¬ TopSeq3 4`, `¬ TopSeq3 5` |
| `not_typedPlusUntyped`, `not_deadFrontierRest`, `not_topBlock2SplitD`, `not_topBlock3SplitD` | corollaries through the existing implications into `TopBlock2` / `TopBlock3` |
| `blockSix2_of_topBlock2Small`, `blockSix3_of_topBlock3Small`, `strictSeparation_three_of_small` | the route still closes if the block statements keep the size hypothesis (new Props `TopBlock2Small`, `TopBlock3Small`, OPEN) |

So the block route without a size hypothesis is dead: "some top-block-2 tie vector loses ≥ 12" and
"some top-block-3 tie vector loses ≥ 18" are false for arbitrary two-key sorter families.
`BlockSix a` itself is NOT refuted (it has the hypothesis `N S + 5 ≤ 6 (m + a)`; the witness has 55 classes
at width 5, far above 25).

## The witness
`hid5`: width 5, 55 gates, 55 classes (reduced), generator `gen2.py` (`build(3, (8, 7, 9))`).
Exact class losses (kernel-checked lower bounds on the residual counts; exact where stated):

| tie | loss |
|---|---|
| top level, either value | exactly 4 (`h5_ge1`, `h5_le1` at value 0, `h5_N_ge`, `h5_N_le`) |
| top two levels, all 4 vectors | ≤ 10 (`h5_ge2`: residual ≥ 45); `#eval`: exactly 10 |
| top three levels, all 8 vectors | ≤ 16 (`h5_ge3`: residual ≥ 39); `#eval`: exactly 16 |

`hid5p` = `hid5` plus the gate `a0 ∧ ¬b0` (56 classes): top tie at 0 loses exactly 5, block of two ≤ 11,
block of three ≤ 17. It is used for `TopSeq 5`, `TopSeq3 5`.

`#eval` only (not kernel-checked): single-tie losses of `hid5`, top to bottom, both values:
4, 6, 6, 11, 14. A width-4 version (40 gates, masks b2, b3, a2) has top 4, level-1 6, block 10 at all four
vectors; another width-4 choice (39 gates, masks a3, b3, a2) has top 5, block 11.

## How the circuit hides two (three) top levels
Selector chain `s_j = [suffix of A from level j < suffix of B] = MAJ(¬a_j, b_j, s_{j+1})`.
Majority commutes with a common XOR mask: `s_j ⊕ m = MAJ(¬(a_j ⊕ m), b_j ⊕ m, s_{j+1} ⊕ m)`.
- Each hidden level j gets its own mask `m_j`, a bottom-level INPUT, and only two readers
  `u_j = a_j ⊕ m_j`, `v_j = b_j ⊕ m_j`.
- Level j holds `s_j ⊕ m_j`; it is computed from `s_{j+1} ⊕ m_{j+1}` and `δ = m_j ⊕ m_{j+1}` by 8 gates
  that never form `s_{j+1} ⊕ m_j` (`y∧z = (y∧z') ⊕ (δ∧y)`, same for NOR, then `MAJ = (x∧(y∨z)) ∨ (y∧z)`).
- Under the tie of level j the masked selector becomes `s_{j+1} ⊕ m_j`, which is NOT a class of the family
  (the family only has `s_{j+1} ⊕ m_{j+1}`), so nothing merges. The masks are distinct at every level, so
  this stays true after tying several levels.
- Level-0 outputs are `AND`, `OR` directly. Other outputs: `d_j`, `σ ∧ d_j`, two XORs, with `σ = s_0`.
Lost classes: level 0: AND, OR, u_0, v_0 (4). Each further hidden level: u_j, v_j, d_j, σ∧d_j, min_j, max_j (6).
Block of h levels: 6h − 2. Cost: about 15 gates per hidden level.
The "trade-off" seen on the corpus (masks die at the next tie) is a small-size effect, not a theorem:
masks taken from the bottom inputs never die.

## Plan items
1. Data (`Data1.lean`, `#eval`): topFour3 (21 classes): top 4 at both values, residual top tie 14, 14.
   astraFourFive (215): top 5, residual top tie 194..197. The corpus itself was not re-run here; the
   existing table (data/core/fan/sequential/REPORT.md) has no K = 4 and K = 5 ⇒ ≥ 13.
2. Structural lemma for exact K = 4: not proved in Lean (dropped once the counterexample was found). On
   paper: the four lost classes are AND, OR and two readers that restrict to ± their co-input.
3. Key step "residual top tie loses ≥ 8": FALSE (`not_topSeq4`).

## New Lean infrastructure in the file (reusable)
- `Cube e M` (substitution `e` = rows of mask `M`), `cube_id`, `cube_top`, `cube1/2/3` (one, two, three top ties).
- `Cube.le_N` / `le_N'`: residual class count ≥ list of table-distinct gates (generalises `length_le_N_resC`).
- `Cube.N_le` / `N_le'` with `coveredBy`: residual class count ≤ (new: exact losses from tables).
- Pitfall met: a closed hypothesis of the form `N X + k = N S` with a concrete circuit makes the KERNEL
  evaluate `N X` when it has to compare two non-identical spellings (Nat literal folding). Keep such
  arithmetic inside lemmas over an abstract `S` (`topSeq_false_of` etc.).

## Smallest remaining open statement
Plain words: a two-key sorter family of width m with fewer than 6m − 4 classes loses at least 12 classes
at some tie vector of its top two levels (and 18 at the top three). Any proof has to use the size bound:
hiding a level costs about 15 gates in the witness, and a small family cannot afford it. A natural atom:
"hiding is expensive" — if the top tie loses ≤ 5, the family has at least c more classes than 6·width − 5.
Lean Props (in `HiddenRefute.lean`):
```lean
def TopBlock2Small : Prop :=
  ∀ w : ℕ, ∀ S : Finset (BF (2 * (w + 3))), SL S → (∀ p, IsWire S (fun z => sort2 (w + 3) z p)) →
    N S + 5 ≤ 6 * (w + 3) → ∃ c0 c1 : Bool, N (S.image (precomp (blk w c0 c1))) + 12 ≤ N S
def TopBlock3Small : Prop := -- same with blk3, 6 * (w + 4), 18
```
with `strictSeparation_three_of_small : TopBlock2Small → TopBlock3Small → 1 ≤ W → StrictSeparation 3 W` proved.
Not tested: whether small witnesses (N ≤ 6m − 5) of low block loss exist; none is known, and such a family
would itself contradict the target bound.

## Files
- `HiddenRefute.lean` — everything above (generated by `assemble.py` from `Bridge.lean`, `main_part.lean`,
  `hid5.txt`, `gendata.out`, `masks.out`).
- `gen2.py` — own circuit generator (not repo code). `GenData.lean`, `Vars5.lean`, `Vars.lean`, `Data1.lean` — `#eval` data.
- `full.sh`, `bisect.sh` — build with a memory guard.
