# Two-key slope 6 from the top (target: ∀ m ≥ 4, SortFamBound 2 m (6m − 2))

Verdict: **INCONCLUSIVE, and the constant is one short even if slope 6 holds.**
- Solver data supports "the top tie kills ≥ 6" at width 3.
- No proof.
- Slope 6 plus the proved seeds gives at most 6m − 3, while the premise needs 6m − 2.

Scripts: `data/core/twokey6/` (`tk.py` kills, `walk3.py` SORT(2,3) families, `adv2.py` adversary adapted from `crazy/adv.py`, `jsonk.py`, `an3.py`).
All solver results are uncertified (CaDiCaL via pysat).

## 1. Additive route (top side)

S is a two-key family at width m+1. T = S | a_top := c, with loss ℓ1. U = T | b_top := c, with loss ℓ2.
U contains a width-m two-key sorter, so
**N(m+1) ≥ N(m) + ℓ1 + ℓ2**, and ℓ1 + ℓ2 is exactly the top-tie kill.

- Proved: ℓ1 ≥ 3 and ℓ2 ≥ 1 (`step4_split`), so **k = 4** (`two_key_N_of_base`, `sortFamBound_two_4w`).
- The I/D split does not add anything. Write T = I ⊔ D, with D the classes depending on b_top; `twoKey_dependent_three` gives |D| ≥ 3m.
  - U consists of I and the zero-restrictions of D, so N(T) = N(U) + ℓ2 is all one gets.
  - The 3m dependent classes include the 2m low outputs. Their restrictions are the width-m sorter outputs, which survive in U, so they are not losses.
  - The b_top := 1 side kills ≥ 2m (every output becomes a literal) but leaves no sorter, so it gives no recursion.
- **k = 6 needs ℓ1 + ℓ2 ≥ 6 for the best tie.** The data shows the split is not fixed.
  Best-tie (ℓ1, ℓ2) over 1774 optimal SORT(2,3) families: (5,1) 925, (4,2) 581, (5,2) 158, (4,3) 87, (3,3) 19, (3,4) 4.
  So neither ℓ1 ≥ 4 nor ℓ2 ≥ 2 holds universally, and a proof must count the whole tie (both tops together), not each zero separately.
  Reading it as a gadget: the dying part matches the LSB construction's top block (c, a, b) → (s, min, max), which costs exactly 6 (`experiments/sort2_upper.md`).
  "Kill ≥ 6" is chain additivity for that top block.

## 2. Top-tie route, solver evidence

| set | families | best top-tie kill |
|---|---|---|
| SORT(2,3), 17 gates (optimal-known), local-resynthesis walk from the repo circuit | 1774 | 6: 1525, 7: 249; **never < 6** |
| repo json SORT(2,2) 9, SORT(2,3) 17, SORT(2,4) 24 gates | 1 each | 6, 7, 7 |
| SORT(2,2) adversary: both ties kill ≤ 5 | r = 9, 10: SAT (kill 5 exists); r ≥ 11: impossible by counting | width 2 is degenerate (residual on 2 variables, only 5 classes exist) |
| SORT(2,3) adversary: both ties kill ≤ 5 | r = 17, 18, 19: **no answer** in 1800 s each | open |

The width-2 step really can kill only 5. So the slope-6 claim can only start at width ≥ 3, i.e. for the step from width 3 down to 2 and above.
The walk sample is all 17-gate families. Non-optimal sizes are covered only by the adversary, which did not finish.
The exhaustive 9-gate SORT(2,2) enumeration did not finish in about 50 min and was stopped. It is irrelevant anyway, since width 2 is degenerate.

## 3. The constant

| seed | step | result | premise 6m − 2? |
|---|---|---|---|
| N(2) ≥ 8 (proved, `sort22_N8`) | kill ≥ 6 from width 3 on | 6m − 4 | fails by 2 |
| N(2) ≥ 9 (SAT-exact SORT(2,2) = 9; not in Lean at family level) | kill ≥ 6 from width 3 on | 6m − 3 | fails by 1 |
| N(3) ≥ 16 | kill ≥ 6 from width 4 on | 6m − 2 | **ok** |
| N(4) ≥ 22 | kill ≥ 6 from width 5 on | 6m − 2 | **ok** |

- **Why one short matters.** With L = 6m − 3, `twoTopZeroW_twoKey_add` gives the residual 8m − 3 = B + 1 at B = 8m − 4. That is the tight case again.
  Equivalently, the three-key chain then sustains exactly 8W − 5, which ties the checker; strict separation needs one more class.
- **Where the +1 could come from:**
  - N(3) ≥ 16, i.e. SORT(2,3) ≥ 16 up to complement (SAT at ≤ 15 gates). The repo's direct SAT timed out at 12–16 (`experiments/sort2_upper.md`).
  - Some width with top-tie kill ≥ 7. Not universal at width 3: 1525 of 1774 families have best kill exactly 6.
  - N(4) ≥ 22, or a +1 elsewhere in the three-key chain.

## Where it stops
- The statement to prove is "the top tie of a two-key sorter family at width ≥ 3 kills ≥ 6". This is chain additivity for the 6-gate top block. The proved count is 4.
- Even with it, a seed of N(3) ≥ 16 is required. That needs SAT for SORT(2,3) at 15 gates, which timed out in the repo's run.

---

## Follow-up: formal pieces and the case split (Lean: `TwoKeyTopSix.lean` (renamed on main), `TwoKeyTopPieces.lean`)

Build: `lake build SortVsCheck.TwoKeyTopPieces` → `Build completed successfully (5498 jobs).` Axioms: standard only.

### Statements
- `TwoKeyTopSix` (width w+2 ≥ 4): the tie at 0 (`emb0`) or the tie at 1 (the 0-tie of the dual family) kills ≥ 6.
- `TwoKeySeed16 := SortFamBound 2 3 16`.
- `sortFamBound_two_six : TwoKeyTopSix → TwoKeySeed16 → ∀ m ≥ 3, SortFamBound 2 m (6m − 2)`, composed into
  `strictSeparation_three_of_twoKeyTopSix`. Main turned these into `TheLemma.lean` (`piece_step`, `piece_seed`).

### Piece S split (all proved except the named residuals)
- `tieKill_of_K`: the 0-tie kills ≥ |K| + 1. K = the first non-symmetric gate g plus every class that is a function of the two top bits alone.
  The proof is `lemma_K` (fixing g's top variable kills K) plus `Mask.drop_one` on the other top bit.
- `tieKill_of_K_unmasked`: ≥ |K| + 2 if the family after `t := 0` is not `Mask.Masked` at the other top bit (`masking_dichotomy`).
- Since |K| ≥ 3 (`three_le_card_KSet`): six is **proved** for |K| ≥ 5, and for |K| = 4 unmasked. Five is proved for |K| ≥ 4, and for |K| = 3 unmasked.
- **S1** `TwoKeyTopFive` ⟸ `TwoKeyThinMaskedOpen` (`twoKeyTopFive_of_thinMasked`; existing open Prop: |K| = 3 and masked).
- **S** `TwoKeyTopSix` ⟸ `TwoKeySixResidualOpen` (`twoKeyTopSix_of_residual`). The residual is: |K| = 3 (masked or not), or |K| = 4 and masked.
- **S2** (the sixth, given the fifth) = the gap between these two residuals:
  - |K| = 3 unmasked (5 proved, 6 open);
  - |K| = 4 masked (5 proved, 6 open);
  - |K| = 3 masked (both open).

### Where real circuits sit (1915 optimal 17-gate SORT(2,3) families, first non-symmetric gate in stored order)
| \|K\| | best top-tie kill 6 | kill 7 |
|---|---|---|
| 3 | 723 | 112 |
| 4 | 939 | 141 |
| ≥ 5 | 0 | 0 |

So the proved cases for six (|K| ≥ 5) **never occur** in optimal circuits. Six always comes from more than K.
What dies under the best top tie:
- 2–4 classes that are functions of the two top bits alone;
- 0–3 other classes that become literals or constants;
- 1–5 merges between distinct classes.

Smallest named open Props (in order of difficulty):
1. `TwoKeyThinMaskedOpen` (S1). Notes §6–8: the doubly masked thin top. The fifth kill must be a reader collapse or a merge (H2 in notes §7.1).
2. `TwoKeySixResidualOpen` (S). It includes the |K| = 4 masked and |K| = 3 unmasked cases. In 1423 of the 1915 optimal families (74 %), at least 3 of the top-tie kills are merges of two distinct classes, not deaths
   (`twokey6/why.py`: (kill, top-only, other-trivial, merges) rows).
   **This merge is the first case that resists**: nothing in the K / masking calculus forces two distinct non-top classes to merge.

### Piece seed (N(3) ≥ 16)
- No proved step reaches it. Lean has N(2) ≥ 8 and a 4-step, which gives 12.
- Solver facts:
  - (a) SORT(2,2) up to complement: 8 gates UNSAT (51 s), so N(2) = 9. Not in Lean.
  - (b) In all 1915 optimal SORT(2,3) families, the **middle tie** (a₁ = b₁ = c, either c) kills exactly 7. In 253 of them the top tie also kills 7.
- So "some tie at width 3 kills ≥ 7" plus N(2) ≥ 9 would give 16. That is two finite facts, both currently solver-only.
- The width-2 residual is not degenerate (4 variables), so the 7 is not forced by counting.
- SAT adversary for "every tie at every level kills ≤ 6" at 17 and 18 gates: running at the time of writing (see the next line).

### Update: seed-free target (`TwoKeyTopSixFrom1`, widths w+2 ≥ 3)
- Both pieces are restated for `1 ≤ w`. `TwoKeyTopFive` and `TwoKeySixResidualOpen` now range over w+2 ≥ 3; the proofs did not use w ≥ 2.
- New: `twoKeyTopSixFrom1_of_residual : TwoKeySixResidualOpen → TwoKeyTopSixFrom1` and
  `strictSeparation_three_of_sixResidual` (`TwoKeyTopPiecesFrom1.lean`). Standard axioms.
- Full `lake build` → `Build completed successfully (5841 jobs).` The only sorries in the tree are main's `TheLemma.lean` pieces.
- Data for the new width 3 → 2 case: in the 1915 optimal SORT(2,3) families the best top tie kills ≥ 6, and |K| ∈ {3, 4}. So all of them fall in the residual Prop.

---

## Forced merges: pattern table (absorbing gates)

Script: `twokey6/absorb.py`. Data: 1915 optimal 17-gate SORT(2,3) circuits, best top tie.
- An **absorbing gate** is a gate f whose tie-restriction equals the restriction of one of its own inputs, where that input is a different class.
  So f merges with its own input.
- Kill = top-only deaths + classes whose restriction becomes trivial + merges.

| kill | top-only | become trivial | merges | absorbing | absorbing with top-independent input | families |
|---|---|---|---|---|---|---|
| 6 | 2 | 0 | 4 | 4 | 2 | 120 |
| 6 | 2 | 1 | 3 | 3 | 1 / 2 / 3 | 266 / 129 / 23 |
| 6 | 2 | 2 | 2 | 2 | 0 / 1 / 2 | 27 / 106 / 26 |
| 6 | 2 | 3 | 1 | 1 | 1 | 26 |
| 6 | 3 | 0 | 3 | 3 | 1 | 635 |
| 6 | 3 | 1 | 2 | 2 | 0 / 2 | 133 / 54 |
| 6 | 4 | 0 | 2 | 2 | 1 | 117 |
| 7 | 2 | 0 | 5 | 4 | 2 | 12 |
| 7 | 2 | 1 | 4 | 3 | 1 / 2 / 3 | 55 / 19 / 4 |
| 7 | 2 | 2 | 3 | 2 | 1 / 2 | 15 / 4 |
| 7 | 2 | 3 | 2 | 1 | 1 | 3 |
| 7 | 3 | 0 | 4 | 3 | 1 | 110 |
| 7 | 3 | 1 | 3 | 2 | 2 | 8 |
| 7 | 4 | 0 | 3 | 2 | 1 | 23 |

Pattern:
- **Every merge in a kill-6 family is an absorbing gate** (merges = absorbing in all 1662 kill-6 families).
- In kill-7 families exactly one merge is not absorbing.
- So "deaths (top-only + trivial) + absorbing gates ≥ 6" is the invariant behind the six on this data. It holds with equality whenever the kill is 6.
- The absorbing input need not be top-independent: 160 families have absorbing gates all of whose absorbed inputs depend on the tops. So the formal version (ii) in the brief (one input independent of the tops) is **too narrow**.
- **The suggested count "≥ 2 absorbing gates outside K when |K| = 3" is false on data**: 29 families with |K| = 3 have exactly 1 absorbing gate (26 with merges 1, 3 with merges 2).
  They make up the six through 3 classes whose restriction becomes trivial. Only the sum is stable, not the absorbing count.
  By |K| (merges, absorbing): |K| = 3: (1,1) 26, (2,1) 3, (2,2) 159, (3,2) 19, (3,3) 418, (4,3) 78, (4,4) 120, (5,4) 12; |K| = 4: (2,2) 304, (3,2) 31, (3,3) 635, (4,3) 110.

### Lean status
- Not attempted beyond the pieces above.
- "Absorbing" is a property of a gate and its inputs, i.e. of an SL derivation, not of the family `Finset`. The existing class calculus (`drop_set`) sees only families, where "merges with its own input" is just "merges".
- A faithful Prop needs a derivation-level count: for any SL derivation of S, deaths + absorbing gates under the 0-tie or 1-tie is ≥ 6.
  Converting it back to N uses `drop_set` with chains of absorbing gates rooted at a non-absorbing class. That is routine, but the count itself is the open content, the same as `TwoKeySixResidualOpen`.
- First case that resists, sharpened: in |K| = 3 families the six is 2 top-only + t trivial + (4 − t) absorbing, with t ∈ {0, …, 3}.
  A proof has to trade "restriction becomes trivial" against "absorbed by own input" for the low-output control gates. No current lemma distinguishes these.

---

## The atom at derivation level: degenerate gates (Lean `TwoKeyDegenerate.lean`)

Full `lake build` → `Build completed successfully (5843 jobs).` Standard axioms only.

### Lean
- `Degen e g U V i`: in a normalised derivation `Theta.Der S k g op U V`, gate i's restriction under e is trivial, or equals up to complement the restriction of one of its inputs U i, V i.
- `degenerate_drop`: any set I of degenerate gates gives `N (S.image (precomp e)) + |I| ≤ N S`.
  The proof follows absorbed-input chains down to a trivial wire or a non-degenerate gate, then applies `drop_set`.
- `degen_of_const_input`, `degen_of_top_reader`: a gate with an input made constant is degenerate. In particular **every gate reading a top bit directly** is degenerate under the 0-tie.
- `TwoKeyTieSixDegenerate` (OPEN):
  - for every derivation of a two-key sorter family of width w+2 ≥ 3, six gates are degenerate under the 0-tie,
  - or six gates of every derivation of the dual family are degenerate under its 0-tie.
- `twoKeyTopSixFrom1_of_degenerate : TwoKeyTieSixDegenerate → TwoKeyTopSixFrom1` and `strictSeparation_three_of_degenerate`.

### Case table by fan-out of x = a_top, y = b_top (1915 optimal SORT(2,3) circuits, best tie; `twokey6/fanout.py`)

Columns:
- **pattern**: (gates reading both x and y ; gates reading x only ; gates reading y only).
- r: direct readers, all degenerate (proved).
- **cascade**: degenerate gates that do not read a top bit.

| pattern | r | degenerate (best tie) | cascade | families |
|---|---|---|---|---|
| (2,0,1), (2,1,0) | 3 | 6 | 3 | 396 + 172 |
| (1,0,2), (1,1,1), (1,2,0) | 3 | 6 | 3 | 14 + 23 + 10 |
| (2,0,2), (2,1,1), (2,2,0) | 4 | 6 | 2 | 37 + 273 + 60 |
| (3,0,1), (3,1,0), (4,0,0) | 4 | 6 | 2 | 160 + 145 + 37 |
| (1,0,3), (1,1,2), (1,2,1), (1,3,0) | 4 | 6 | 2 | 10 + 45 + 42 + 28 |
| (2,0,3), (2,1,2), (2,2,1), (2,3,0) | 5 | 6 | 1 | 7 + 139 + 137 + 15 |
| (3,0,2), (3,1,1), (3,2,0) | 5 | 6 | 1 | 34 + 51 + 28 |
| (1,1,3), (1,2,2), (1,3,1), (1,4,0) | 5 | 6 | 1 | 4 + 20 + 20 + 8 |

Findings:
- **Degenerate count under the best tie is exactly 6 in all 1915 families**, including the 253 whose class kill is 7.
  Their 7th class kill is a non-absorbing merge, which is not a degenerate gate.
- So `TwoKeyTieSixDegenerate` holds on all data, and it is tight.
- Direct readers give r ∈ {3, 4, 5}. Every pattern needs a **cascade of 6 − r** degenerate gates that do not read x or y.

### The atom (surviving bad patterns)
- No fan-out pattern reaches 6 from direct readers alone. All patterns survive the "direct readers" count.
- The hardest and most common is **r = 3**: (2,0,1) / (2,1,0), and (1,·,·) with three readers. That is 615 of 1915 families.
  - x and y are read by AND/OR-type gates plus one more reader.
  - Six then needs **three cascade degenerations**: gates whose input became constant, gates whose two inputs merged, or absorbing gates.
- Classical gate elimination guarantees about one cascade step per eliminated reader. The atom is:
  **cascade ≥ 6 − r, where r = number of gates reading a top bit directly.**
- Out-degree of a top bit can be 1 on data. In patterns (1,0,2) and (1,0,3) (24 families), x is read by a single gate, which also reads y.
  So the classical "each variable has out-degree ≥ 2" move is not available, and the cascade must come from the circuit below the readers.

---

## Every level, and what the cascade is made of

Scripts: `twokey6/levels.py`, `twokey6/cascade.py`. Data: the same 1915 optimal SORT(2,3) circuits.

### Per level (tie a_j = b_j = c, best c)
| level j | degenerate gates under the best tie |
|---|---|
| top (0) | **6 in all 1915** |
| middle (1) | **7 in all 1915** |
| bottom (2) | 5 or 6 |

- The max over levels is 7 in all 1915.
- Level-choice rules:
  - "top": always 6.
  - "middle": always 7.
  - "max fan-out": 6 or 7.
  - "first read in topological order": 5 in 29 families. **This rule fails.**
- Some level has r_j ≥ 4 direct readers in 1850 of 1915 families.
- So at width 3, the interior pair is the strong one (7 = slope 7). Interior ties are what `TwoKeyPairSixFrom1` can exploit.

### What the cascade is (best tie)
| level | composition of the degenerate gates | families |
|---|---|---|
| top | 4 direct + 2 input-constant | 798 |
| top | 3 direct + 3 input-constant | 545 |
| top | 5 direct + 1 input-constant | 401 |
| top | 3 direct + 2 input-constant + 1 inputs-merged | 70 |
| top | 5 direct + 1 inputs-merged | 62 |
| top | 4 direct + 1 input-constant + 1 inputs-merged | 39 |
| middle | 4 direct + 3 input-constant | 909 |
| middle | 3 direct + 4 input-constant | 605 |
| middle | 5 direct + 2 input-constant | 401 |

- Labels: "direct" = reads a_j or b_j. "input-constant" = one input's restriction is constant. "inputs-merged" = both inputs restrict to the same class.
- **The cascade is almost entirely successors of gates that became constant.** Absorbing gates in the narrow sense never appear in the cascade.
  The earlier absorbing count was taken at the class level, and was mostly these same direct readers.
- At the middle level, every family is direct + input-constant = 7.

### Lean (`TwoKeyDegenerate.lean`, `TwoKeyPairDegenerate.lean`; full build `Build completed successfully (5847 jobs).`)
- `degen_of_const_parent`: a gate reading a gate whose restriction is constant is degenerate. This is the cascade move that the data uses.
- `degen_of_pair_reader`: a gate reading a_j or b_j is degenerate under the tie at j.
- `TwoKeyPairTieSixDegenerate` (OPEN, any pair j) → `TwoKeyPairSixFrom1` (`twoKeyPairSixFrom1_of_degenerate`) → `strictSeparation_three_of_pairDegenerate`.
- Unconditional derivation-level number for the best pair: only what the direct-reader lemma gives. That is ≥ 1 per tied position (every output-relevant bit is read). Nothing better is proved.
  The family-level 4 for the top pair (`step4`) does not transfer, since family kills need not come from degenerate gates.

### The cascade lemma asked for (irrelevant variable)
- **The general form is false.** Fixing a variable read by t gates forces only those t gates to be degenerate.
  Example: p = v ⊕ a, q = v ⊕ b, s = p ⊕ q. Fixing v makes p and q degenerate, while s restricts to a ⊕ b, which equals neither input's restriction.
  So no "cancellation costs k" lemma holds without sorter semantics.
- The forced cascade the data shows is narrower and provable gate by gate (`degen_of_const_parent`): it comes from **direct readers that become constant**.
  Under the 0-tie these are the AND-type readers, e.g. x ∧ h, and AND(x, y) itself.
- So the atom sharpens to:
  **(direct readers of a_j, b_j) + (non-direct successors of gates that become constant) ≥ 6 for some j and c.**
  This holds with equality at the top level and as 7 at the middle level on all data.
- The open content: AND-type readers must exist and must have enough successors.
  A circuit whose readers of the tied bits are all XOR-type has no constant gate, and then needs merges. The 171 families with an "inputs-merged" cascade gate are the ones closest to that.

---

## Reader types (isolating the atom)

Scripts: `twokey6/readers.py`, `readers2.py`, `ex5.py`. Data: the same 1915 optimal SORT(2,3) circuits.

### Data
Per tie, count **R ∪ Succ(C)** = (direct readers of a_j, b_j) ∪ (successors of every gate whose restriction is constant), at the best c:

| level | R ∪ Succ(C) | actual degenerate | families |
|---|---|---|---|
| top | 6 | 6 | 1781 |
| top | 5 | 6 | 134 (the sixth is a gate whose two inputs merge) |
| middle | 7 | 7 | **1915** |
| bottom | 5 / 6 | 5 / 6 | 874 / 1041 |

- Taking successors of constant **readers only** gives less: top 4–6, middle 6–7. Constants propagate one level further.
- Most common configurations, as (both-readers, AND-type single readers, XOR-type single readers, constant readers, their successors):
  - top: (2,0,1,2,2) 434, (3,0,1,3,2) 241, (2,2,1,3,1) 122;
  - middle: (1,0,3,2,3) 473, (1,0,4,3,2) 401, (1,0,2,2,3) 254.
- **Single-variable readers are mostly XOR-type.** At the middle level most families have no AND-type single reader at all.
- The constants come from the gates reading both tied bits (AND(a,b), OR(a,b) and similar), and from XOR readers whose other input is itself a constant gate.

### Lean (`TwoKeyReaderCount.lean`; full build `Build completed successfully (5849 jobs).`, standard axioms)
- `degen_of_lit_input`: reads a_j or b_j, possibly negated.
- `degen_of_const_parent`: reads a gate whose restriction is constant.
- `degen_of_merged_inputs`: its two inputs restrict to the same class up to complement.
- `LocalDegen j g U V i` bundles the three (either input side), and `degen_of_local` proves each is `Degen`.
- `TwoKeyPairTieCount` (OPEN): some pair j has six `LocalDegen` gates, on the family or on the dual.
  `pairDegenerate_of_count`, then `strictSeparation_three_of_pairCount`.
- Not proved (semantic facts):
  - each of a_j, b_j has a reader;
  - some reader becomes constant;
  - a constant non-output gate has a successor.
  These need the sorter's dependence structure on a derivation, which the existing class-level lemmas do not provide. The first is routine by induction over `Der` plus one dependence witness, but I did not formalize it.
- The suggested "some reader of a_j is AND-type, else outputs are affine in a_j" is **false on data**. Most middle-level families read a_j and b_j singly only through XOR gates. The AND-type behaviour sits in the both-reader gates and downstream.

### The atom (one named Prop, and the smallest fragment)
- Lean: `TwoKeyPairTieCount`. The data says the only way to fall below the R ∪ Succ(C) count is the **doubly XOR-masked pair**.
- Informal shape: *every single-variable reader of a_j and b_j is an XOR gate a_j ⊕ h_a or b_j ⊕ h_b, and among R ∪ Succ(C) there are only five gates. Then a gate reading two masked wires whose masks agree after the tie (inputs merged) must exist.*
- Smallest fragment, taken from a 17-gate optimal circuit where the top tie has R ∪ Succ(C) = 5:
  ```
  g0 = AND(a0, b0)    g8 = OR(a0, b0)          (both-readers, constant under the tie, no successors)
  g6 = a0 XOR g4      g7 = b0 XOR g4           (XOR masks with the same h = g4)
  g9 = AND(g6, g7)                              (inputs merge under a0 = b0: the sixth degenerate gate)
  g10 = b0 XOR g9                               (third XOR reader)
  ```
- Readers {g0, g6, g7, g8, g10} = 5. No constant gate has a successor. The sixth is g9 (merged inputs).
- **Next atom:** in the XOR-masked case, show the two masks must meet in a common gate (or another merge occurs) before the low outputs separate "tops differ" from "tops equal".

---

## Semantic facts in Lean, and the masks-meet test

### Lean (`TwoKeyTopThree.lean`; full build `Build completed successfully (5851 jobs).`, standard axioms)
- **`top_three_degenerate` (unconditional).** In every normalised derivation of a two-key sorter family of width w+2, the top 0-tie makes three distinct gates degenerate:
  - the gate whose function is a_top ∧ b_top (restriction constant);
  - the gate whose function is a_top ∨ b_top (restriction constant);
  - the **first gate not symmetric in (a_top, b_top)**. All its inputs are earlier symmetric gates or trivial wires, so one input is ± a_top or ± b_top (`triv_notSym`), and it is a direct reader.
- `top_three_drop`: hence N(S | top tie) + 3 ≤ N S via `degenerate_drop`. Family level already has 4 (`step4`); this is the derivation-level count.
- **Number proved unconditionally for the best pair at derivation level: 3** (top pair).
- The three facts listed last time:
  - "a_top or b_top has a reader": **proved** inside `top_three_degenerate`, as the first non-symmetric gate.
    "Each of a_j and b_j separately has a reader" is not formalized.
  - "a gate reading both tied bits exists, or the pair is masked": **not a theorem** at derivation level.
    The AND and OR classes exist (`top_data`), but in an arbitrary derivation they need not be computed from the literals directly.
  - "a constant non-output gate has a successor": **false for general SL families.** `Der` allows unused gates, since a family need not be the cone of its outputs.
    It needs a minimality hypothesis (`R1` monotonicity in `data/twokey/theory/notes.md`: one may assume the cone, and kills only grow with extra gates). Not formalized.

### Masks-meet test on the 134 top-tie families with R ∪ Succ(C) = 5 (`twokey6/masks.py`)
| sixth degenerate gate (op) | its two inputs | families |
|---|---|---|
| OR / AND / ¬A∧B / A∧¬B | mask(a0) = a0 ⊕ h and mask(b0) = b0 ⊕ h' | 32 + 30 + 15 + 12 = **89** |
| OR / AND | two deeper wires (neither reads a0 or b0) that merge | 20 + 13 = 33 |
| OR / ¬A∧B / AND / A∧¬B | one mask, one deeper wire | 6 + 3 + 2 + 1 = 12 |

- In all 134 families, AND(a0, b0) and OR(a0, b0) are computed **directly** from a0 and b0 (both-readers = 2).
  So the premise "a ∧ b must be computed from masked wires" does not occur in optimal circuits.
- The sixth gate is always an **AND-type gate whose two inputs merge under the tie**. In 89 of 134 these are the two masks themselves, i.e. masks of a0 and of b0 with the same partner after the tie.
  This is the gate that separates "a0 < b0" from "a0 > b0" for the low outputs.
- **Masks-meet lemma (stated, not proved).** If every single-bit reader of a_top and b_top is an XOR mask, then some AND-type gate has two inputs that agree up to complement under the tie, one depending on a_top and one on b_top.
  On data it holds in all 134 such families. In 45 of them the meeting point is one or two levels below the masks.

---

## Masks-meet: proof attempt and the sub-claim it stalls on

Quadrant view at the top pair (x = a_top, y = b_top). Write f = (f00, f01, f10, f11), functions of the low bits.
f is **affine in (x, y)** iff f00 ⊕ f01 ⊕ f10 ⊕ f11 = 0. XOR gates preserve affinity; AND-type gates need not.
Every low output is non-affine: for m₁ the quadrants are (lo₁, a₁, b₁, lo₁), so the XOR of the four is a₁ ⊕ b₁ ≠ 0. AND(x, y) and OR(x, y) are non-affine too.

### The suggested proof idea fails as stated
"The first non-affine gate is AND-type with merging inputs." The first non-affine gate is AND(x, y) or OR(x, y) itself, a both-reader that is already counted.
Excluding direct readers and taking AND-type gates with **both inputs affine** and output non-affine (`twokey6/affine.py`, 1915 families):

| R ∪ Succ(C) at best c | affine-input AND gate | families |
|---|---|---|
| 5 | exists, inputs **merge** (the two masks) | 89 |
| 5 | none; the merge is between two non-affine deeper wires | 45 |
| 6 | exists, inputs do **not** merge | 431 |
| 6 | none | 1350 |

- So affine-input AND gates exist in 520 families, but merge in only 89.
  "Every non-affine gate built from affine inputs has merging inputs" is **false**, with 431 counterexamples.
- On data the merge is needed exactly when R ∪ Succ(C) = 5, and it sits either at the masks (89) or deeper (45).

### Exact sub-claim (where the proof stalls), tested
Let F be the cone of its outputs, a named minimality hypothesis, not assumed silently. Fix a tie c, and let R ∪ Succ(C) be as before.

**MasksMeet(c):** if |R ∪ Succ(C)| ≤ 5, there is a gate op(p, q) outside R ∪ Succ(C) with norm(p|tie) = norm(q|tie), i.e. inputs merged.

It holds at the best tie in all 134 count-5 families (89 masks + 45 deeper). It is vacuous in the other 1781. It is exactly the remaining case of `TwoKeyPairTieCount` at the top pair, so it is not a smaller statement.

A strictly smaller dichotomy that is true on all 1915 families, and would be the next thing to prove:
- (D1) **if an affine-input AND gate exists and its inputs do not merge, then |R ∪ Succ(C)| ≥ 6** (431 of 431);
- (D2) **if no affine-input AND gate exists and |R ∪ Succ(C)| ≤ 5, then two non-affine wires merge under the tie** (45 of 45).

Why the proof stalls on (D1): the non-merging affine-input AND gate does not itself become degenerate. The sixth count then comes from a constant-gate successor elsewhere, and nothing local links the two.
Lean: nothing new proved this round. The cone minimality Prop is not formalized, since no theorem would use it yet.

### Seed adversary (result)
`adv2all.py 3 r 6`: an r-gate SORT(2,3) circuit in which every tie at every level kills ≤ 6.
- r = 17: no answer in 3600 s (no SAT, no UNSAT).
- r = 18: no answer in 3600 s.
So "some tie at width 3 kills ≥ 7" stays supported only by the 1915 optimal families.

---

## Testing the amortised potential Ψ = N − 2·M (STATUS_atom.md)

Scripts: `twokey6/masked.py`, `lam.py`.
Pair j is **masked**: every reader of a_j, b_j is XOR-type and no gate reads both.
X_j is the number of XOR-type single-bit readers of pair j.

### (1) M
- **M = 0 in all 1915 optimal SORT(2,3) families** (every pair has a both-reader or an AND-type reader).
- **M = 0 in all 73 width-2 circuits** of the SAT pool (33 nine-gate, 40 ten-gate).
- So Ψ = N on all data. The masked case of the potential is never exercised by optimal circuits.

### (2) X_j and the step
X_j distribution (level: count of families with X = 0, 1, 2, 3, 4):
| level | X = 0 | 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|
| top | 210 | 1236 | 407 | 62 | — |
| middle | — | 351 | 450 | 713 | 401 |
| bottom | — | 358 | 728 | 632 | 197 |

Top pair, count = |R ∪ Succ(C)| at best c (no merge gates) vs X_top: (5, 1) 45, (5, 2) 27, (5, 3) 62, (6, 0) 210, (6, 1) 1191, (6, 2) 380.

Potential with partial masks, Ψ_λ = N ∓ λ·Σ_j X_j. The step condition at pair j is count_j ± λ·(X_j − ΔX_others) ≥ 6:
- **Subtractive (Ψ = N − λΣX, λ > 0)**: fails at the top pair for every λ > 0.
  The 134 count-5 families need count ≥ 6 + λ·X_top with X_top ≥ 1, and ΔX_others = 0 at the top.
- **Additive (Ψ = N + λΣX)**: the top-pair step holds for λ ≥ 1 (count + X_top ≥ 6 everywhere; 5 + 1).
  But it is useless at the end: N = Ψ − λΣX, and ΣX can be about 3–4 per pair, so the slope drops to 6 − 3λ or worse.
- **Best pair per family, λ = 0**: holds (the middle pair has count 7). This is not a potential argument, just the pair choice.
- Conclusion: no weight λ on partial masks gives a usable potential on this data. The only working pieces are the pair choice and the full-mask term, and the latter is never active.

### (3) P2: does a tie raise X or M of another pair?
| tied pair → other pair | ΔX = 0 | +1 | +2 | +3 | −1 | −2 |
|---|---|---|---|---|---|---|
| top → middle, top → bottom | all 3830 each | | | | | |
| middle → top | 3830 | | | | | |
| middle → bottom | 1494 | 724 | 128 | 14 | 1202 | 268 |
| bottom → top | 3830 | | | | | |
| bottom → middle | 1094 | | | | 2736 | |

(Counts are over 1915 families × 2 constants.)
- **M never increases**: no tie creates a masked pair. **(P2) holds for M on all data.**
- **X can increase**: tying the middle pair raises X of the bottom pair by up to 3 in 866 of 3830 cases. Degenerate gates are replaced by their XOR partners, so a bottom-bit reader can become XOR-type.
  So a potential in X (partial masks) would have to pay for these increases. Another reason the λ-version fails.

### D1 (continued)
Not advanced this round beyond the tables above. The 431 families with a non-merging affine-input AND gate all reach 6 through constant-gate successors, and the link between the two is still not identified.

---

## DegSix test (STATUS_atom.md, latest section)

D_j(c) is the number of gates with an input whose restriction under a_j = b_j = c is constant, or whose two inputs restrict to equal or complementary functions. Script: `twokey6/degsix.py`.

| set | circuits | min over circuits of max over (j, c) | top: max_c D | middle | bottom | D ≤ 5 at every (j, c) |
|---|---|---|---|---|---|---|
| width 3, 17 gates (optimal walk) | 1915 | **7** | 6 (all) | 7 (all) | 5: 874, 6: 1041 | **none** |
| width 3, 18 gates (cone-minimal, distinct classes; `grow18.py 1`) | 1066 | **6** (1 circuit), 7: 590, 8: 475 | 5: 3, 6: 661, 7: 402 | 6: 1, 7: 590, 8: 475 | 5–7 | **none** |
| width 3, 19 gates (`grow18.py 2`) | 715 | **7** | 5: 1, 6–9 | 6: 3, 7–9 | 5–8 | **none** |
| width 2, 9 gates (optimal) | 33 | **6** (12), 7 (21) | 5: 13, 6: 20 | 5: 6, 6: 6, 7: 21 | — | **none** |
| width 2, 10 gates | 40 | **6** (2), 7, 8 | 5–8 | 5–8 | — | **none** |

- **DegSix holds on all 3769 circuits tested.**
- Width 3: min 7 on optimal circuits and 6 on the non-optimal ones. Width 2 (the step to width 1): min 6.
- The top pair alone is **not** always ≥ 6 off the optimum: 4 non-optimal circuits have top D = 5. Some other pair (middle) then gives ≥ 6.
  So the pair choice in `TwoKeyPairSixFrom1` is needed.
- No family has D ≤ 5 everywhere. So there is no evidence of a non-local merge being needed.
- The 18/19-gate circuits come from resynthesising a 3-gate window of an optimal circuit with 4 or 5 free slots (distinct classes, all gates used). They are not uniform samples.

### Lemma D in Lean: already implied
- Lemma D (kill_j(c) ≥ D_j(c) for circuits with distinct classes) is exactly `degenerate_drop` applied to the gates of `LocalDegen` (`TwoKeyReaderCount.lean`).
  - "input constant": `degen_of_lit_input` for the tied literal, `degen_of_const_parent` for an earlier gate with constant restriction;
  - "inputs equal/complementary": `degen_of_merged_inputs`;
  - `degen_of_local` bundles them.
- `Theta.Der` is a derivation with distinct non-trivial classes, so the distinct-classes hypothesis is built in.
- **DegSix is `TwoKeyPairTieCount`** (for every derivation, some j has six `LocalDegen` gates, on the family or its dual). `strictSeparation_three_of_pairCount` already derives three-key separation from it.
- One difference: DegSix as stated quantifies over cone-minimal circuits. `TwoKeyPairTieCount` quantifies over every derivation of every SL family, so it is a stronger statement.
  The cone reduction (kills only grow with extra gates) is not formalized; that is the bridge noted in STATUS_atom.md.

---

## Attack on DegSix, the exactly-6 configurations, and the Lean test harness

### (1) Attack: SAT for D ≤ 5 at every (j, c)
- `twokey6/adv_deg.py w r K T` encodes: an r-gate two-key sorter, distinct classes, every gate used, with D_j(c) ≤ K for all j, c. D is counted from the gates' own inputs, exactly as in `degCount`.
- Sanity: w = 2, r = 9, K = 6 is SAT in 2.2 s. The circuit is `s22` in `CircTestCheck.lean`, `maxDeg = 6` by `decide +kernel`.
- Runs at the time of writing:
  - w = 2, r = 9, K = 5: **no answer in 700 s** (killed);
  - w = 2, r = 10, 11, 12, K = 5: running;
  - w = 3, r = 17, 18, K = 5: running, 1800 s each.
- No circuit with D ≤ 5 everywhere found so far. The lowest max-D value reached is 6, at width 2 by the SAT sanity run and at width 3 by one 18-gate circuit.
- The window hill-climb was not run separately: the direct SAT encoding is the stronger version of the same search.

### (2) The exactly-6 circuits: which six gates (`twokey6/six.py`)
| circuits | best tie | the six |
|---|---|---|
| width 2, 6 circuits | bottom | 1 both-reader, 1 single reader, 4 constant-successors |
| width 2, 3 | top | 4 both-readers, 2 constant-successors |
| width 2, 2 | top | 3 both-readers, 1 single reader, 2 constant-successors |
| width 2, 2 | bottom | 4 single readers, 2 constant-successors |
| width 2, 1 | top | 2 both-readers, 2 single readers, 2 constant-successors |
| width 3, 18 gates, 1 | bottom (also middle) | 1 both-reader, 3 single readers, 2 constant-successors |

- **No merged-input gate appears in any exactly-6 circuit.** The six are always readers plus successors of constant gates, with **at least 2 constant-successors** in every case.
- The guess "2 both-readers + ≥ 2 single readers + 2 more" is **not** the pattern. The stable part is: readers (2 to 4) + constant-successors (2 to 4) = 6.

### (3) Cone reduction
Already on main: `kill_mono` and `topTieOpen_of_min` in `TopTie.lean` (two-key lead). I wrote a duplicate; the full build rejected the name clash, and I removed it before committing.

### Lean test harness (user policy: tests as computable Lean)
- `SortVsCheck/CircTest.lean` holds the computable defs on gate lists with `Nat` truth tables: `evalC`, `tieMask`, `degCount n gs j c`, `maxDeg n w gs`, `sortOut`, `isSorter`.
- `SortVsCheck/CircTestCheck.lean` has checks by `decide +kernel` (kernel reduction, no `native_decide`):
  - the AND/OR one-bit sorter;
  - a non-sorter;
  - the 9-gate width-2 sorter `s22` with `isSorter = true` and `maxDeg = 6`.
- `DegSixMain.lean` with `lake exe degsix FILE.json …` (lakefile `[[lean_exe]] degsix`, not a default target) reads the exported circuits (`twokey6/circuits/*.json`, via `export_json.py`), asserts `isSorter` on each, and prints min / distribution of `maxDeg`.
- **Comparison on all 3769 circuits: identical** to `degsix_json.py` (Python, same count) on every file:
  - w3_17: all 7;
  - w3_18: 6 / 7 / 8 = 1 / 590 / 475;
  - w3_19: 7 / 8 / 9 = 77 / 397 / 241;
  - w2: 6 / 7 / 8 = 14 / 50 / 9.
  All circuits are sorters.
- Run times: Lean `lake exe degsix` **1.9 s** (including JSON parsing and the sorter checks), Python **1.2 s**.
- **Link to `LocalDegen`: NOT proved.** `degCount` counts the three `LocalDegen` kinds on the circuit's own gate list.
  The correspondence needs a bridge from gate lists with `Nat` tables to `Theta.Der` with `BF` functions, and that bridge is not written. This is stated in the file header.
- Full `lake build` → `Build completed successfully (5857 jobs).`

---

## Refined MaskedTopReader on all held circuits (Lean `lake exe masktest`)

New computable defs in `SortVsCheck/CircTest.lean`:
- `varMask`, `eqOn`, `trivOn`, `degenOn`;
- `maskedTopHyp n gs t c` (the hypothesis);
- `maskedTopStats` (diagnostics);
- `tieClasses n gs c`: classifies the gates degenerate under the top tie as constant input / twin input / other local (restriction trivial or equal to an input) / non-local merge (equal up to complement to an earlier node that is not an input).

`MaskTestMain.lean` is the exe `masktest` (lakefile, not a default target). Run time 1.8 s for all files.
Full `lake build` → `Build completed successfully (5857 jobs).`

- **The hypothesis** (t := c for t ∈ {a_top, b_top}; t' the other top bit):
  - in the restricted circuit (non-degenerate gates), t' has exactly one direct reader;
  - that reader is XOR-type;
  - no restricted gate computes ± t'.
- A first version also forbade degenerate gates computing ± t'. That made the hypothesis **never** hold, because OR(t, t') restricts to t' under t := 0 (AND does so under t := 1).
  Excluding degenerate gates, as in the restricted circuit U of STATUS_atom.md, it occurs:

| set | (circuit, t, c) cases | hypothesis holds |
|---|---|---|
| width 2 (73 circuits) | 292 | 41 |
| width 3, 17 gates (1915) | 7660 | 371 |
| width 3, 18 gates (1066) | 4264 | 212 |
| width 3, 19 gates (715) | 2860 | 137 |

The gates degenerate under the tie in those cases, as (constant input, twin input, other local, non-local):
- **width 3, 17 gates:** (5,1,0,0) 332, (5,1,0,1) 39. Local total is 6 in every case, i.e. 2 beyond the proved 3+1.
- **width 3, 18 gates:** local total ≥ 6 in all 212 cases. The non-local count ranges 0–2.
- **width 3, 19 gates:** local total ≥ 6 in 135 of 137. The two exceptions are **(5, 0, 0, 1)**: 5 local + 1 non-local merge.
- **width 2:** local total 4–6, with 0–1 non-local. For example (4,0,0,1) and (4,0,1,0) ×12. Width 2 is outside the claim's range (≥ 3).

Verdict on the refined claim ("at least two beyond 3+1, local or non-local"):
- **holds in all 720 width-3 cases**;
- the purely local version (two `LocalDegen` beyond 3+1) holds in 718 of 720;
- the 2 exceptions are 19-gate circuits where one of the two extra kills is a non-local merge.
So non-local merges are real but rare, and appear only off the optimum.

### Where the Lean test tool stands
- Computable: `evalC`, `degCount`, `maxDeg`, `isSorter`, `maskedTopHyp`, `tieClasses`.
- `decide +kernel` checks in `CircTestCheck.lean`.
- Two exes, `degsix` and `masktest`. `degsix` agrees exactly with Python on 3769 circuits.
- **Not proved:** the correctness link from these Nat-table counts to the `BF`-level Props (`LocalDegen` on `Theta.Der`). It needs a gate-list-to-`Der` bridge. Until then the exe outputs are computations, not theorems.

---

## Shapes of the stuck cases (Lean `tieShape`, `twinOnR`, `maskedReader` in `CircTest.lean`; `lake exe masktest`)

r is the unique XOR reader of t' in U, and h its other input. The roles below are taken relative to r and h:
- `topreader`: a gate reading a top bit;
- `succ(r)`, `succ(h)`: a gate reading r, resp. h;
- `g`: any other gate.

### (1) Optimal width-3 circuits (371 cases): exactly 4 shapes
| shape | degenerate gates under the top tie (besides 2 both-readers) | cases |
|---|---|---|
| S1 | masks t⊕h and t'⊕h (= r), a third mask t⊕succ(r), **twin(r, other mask)** | 124 |
| S2 | 2 × const-input(top-reader; h), mask (other = succ(r)), **twin(r, succ(h))** | 115 |
| S3 | const-input(succ(r); h), masks t⊕h, t'⊕h, **twin(r, other mask)** | 108 |
| S4 | AND-type reader of r, mask (other = h), const-input(top-reader / succ(r)), **twin(h, r)** | 24 |

- In every optimal case there is **exactly one twin gate, and one of its inputs is r**.
  S1 and S3 are the masks-meet configuration: AND(t ⊕ h, t' ⊕ h), whose inputs merge under the tie.
- Across all sets, "some gate has a twin input pair with one input = r or a reader of r" (`twinOnR`) holds in:
  - **371 / 371** optimal cases;
  - 210 / 212 (18 gates);
  - 125 / 137 (19 gates).
  The non-optimal circuits show many more shapes (about 20 each), so no ≤ 3-shape classification exists off the optimum.
- Not stated as a Lean Prop: there are 4 shapes, not ≤ 3, and `twinOnR` fails off the optimum.
  The candidate Prop for optimal circuits is "the stuck case has a twin gate with input r" (`twinOnR = true`).

### (2) The two exceptions
- Both come from the **same 19-gate circuit** (c = 0 and c = 1; t = a_top).
- `degCount` per (j, c) there: top (5, 5), **middle (8, 8)**, bottom (5, 5).
- So the middle pair gives 8 locally. DegSix holds there through the middle pair, as the overall count said.

### (3) Bridge gate list ↔ `Theta.Der`: not done
What is needed, in order:
- (a) `evalBF n gs : List (BF n)` with `evalC` tables correct: bit r of the table of node v equals the function of v at the row encoded by r. This is a `foldl` induction plus a `Nat.testBit` lemma for the masks.
- (b) Normalisation: from a gate list with distinct classes, a `Theta.Der` of its family with the same gates in order (`exists_der` only gives some derivation).
- (c) `degCount n gs j c = (I.card)` for the set I of indices with `LocalDegen` under `embAt`. This needs the two-key variable layout (`pos i l`, 2l + i in the tables) to match `embAt w j`.

Until (a)–(c) exist, the exe counts are computations only.

---

## Trade-off tests T1 / T2 (Lean `lake exe tradeoff`, `TradeoffMain.lean`)

- Data: all held width-3 circuits.
  - The earlier sets: 17 gates (1915), 18 (1066), 19 (715).
  - New non-optimal sets from `grow18.py` with other windows: 18 gates k = 4 (232), 19 gates k = 4 (191), 20 gates k = 3 (185), 20 gates k = 4 (109).
  - Counts per r include duplicates between files.
- Every circuit is asserted to be a sorter.
- Per circuit: r (gates) and D_j = max_c `degCount` for j = top, middle, bottom.

| r | circuits | min D_top | min D_mid | min D_bot | min (D_top + D_mid + D_bot) | min max D | circuits with max D = 6 |
|---|---|---|---|---|---|---|---|
| 17 | 1915 | 6 | 7 | 5 | 18 | 7 | 0 |
| 18 | 1298 | 5 | 6 | 5 | 18 | 6 | 1 |
| 19 | 906 | 5 | 6 | 5 | 18 | 7 | 0 |
| 20 | 294 | 6 | 6 | 4 | 20 | 7 | 0 |

### T1: inequalities that hold on all data
- **D_top + D_mid + D_bot ≥ 18 = 6·w**, for every r. Strongest affine versions in r: sum ≥ 18, sum ≥ 16 + (r − 17), sum ≥ 14 + 2(r − 17).
  With the r-term, the r = 17 case binds for slope ≤ 2.
- **D_top ≤ 5 ⇒ D_mid ≥ 8**: every circuit with a weak top pair has middle pair 8.
- max D ≥ 6 (best constant). Also max D ≥ 7 for every r ≠ 18.
- D_mid ≥ 6 always. D_top + D_mid ≥ 12 always.
- The pair-sum form is the most suggestive: **the per-pair counts average at least 6** on every circuit, which would give max D ≥ 6 by averaging.
  A width-general version, Σ_j D_j ≥ 6w, is the natural candidate statement. It is not tested at width 4 (no width-4 circuits held).

### T2: does a weak tie cost an extra gate?
- At r = 17 (optimal), max D ≥ 7 on all 1915.
- **The only circuit with max D = 6 has r = 18.**
- On data, then: "best tie 6 only with an extra gate". The potential would be r − 17 ≥ 6 − max D + … against max D ≥ 7 at the optimum.
- Caveat: it is one circuit. The non-optimal sets are resynthesised windows of optimal circuits, not uniform samples, and there are no width-4 data.

### DegSix SAT runs (final)
- w = 2, r = 9, K = 5: no answer in 700 s.
- w = 3, r = 17, 18, K = 5: no answer in 1800 s each.
- w = 2, r = 10–12: no answers recorded (the shell loop's output file is empty, so they timed out).
- No counterexample to DegSix.

Bridge (a)–(c): next.

### Bridge step (a): done (`SortVsCheck/CircTestBridge.lean`, standard axioms)
- `evalRow n gs r` evaluates the gate list on one row as Booleans. `ttBit tt a b` is the gate truth table.
- `evalC_testBit (hr : r < 2^n) gs v : Nat.testBit (evalC n gs)[v]! r = (evalRow n gs r)[v]!`. The `Nat` truth tables are correct row by row.
- Supporting lemmas: `testBit_foldl_set`, `inputTable_testBit`, `full_testBit`, `gateTable_testBit`, `push_nat`, `push_bool`, `fold_inv`.
- Full `lake build` → `Build completed successfully (5867 jobs).`
- Remaining:
  - (b) gate list with distinct classes → `Theta.Der` of its family;
  - (c) `degCount` = number of `LocalDegen` gates under `embAt`, including the variable-layout match `2l + i` ↔ `pos i l`.

---

## SumSix (Σ_j max_c D_j(c) ≥ 6w): repo circuits, width 2, per-gate view

Exported every two-key circuit in the repo with m ≤ 8 (`twokey6/export_repo2.py` → `circuits/repo2/`):
- `experiments/sort2_msb.json` (w = 2–6) and `sort2_lsb.json` (w = 2–8);
- `twokey/newupper/circ_2_{3..6}`;
- `machine/circuits/sort_2_{2,3,4,8}`.
The long-key circuits of STATUS_longkeys.md are three-key, so they are not included. Counts are by `lake exe tradeoff`.

| circuit | r | D per pair (top … bottom) | Σ D | Σ D − 6w |
|---|---|---|---|---|
| lsb w = 2 | 11 | 6, 6 | 12 | 0 |
| lsb w = 3 … 8 | 7w − 3 | 6, 7, 7, …, 7 | 7w − 1 | w − 1 |
| msb w = 2 | 9 | 6, 5 | **11** | **−1** |
| msb w = 3 … 6 | 8w − 7 | 8, …, 8, 5 | 8w − 3 | 2w − 3 |
| machine w = 2 | 9 | 6, 5 | **11** | **−1** |
| machine w = 3, 4, 8 | 17, 24, 52 | 6, 7, …, 7, 6 | 19, 26, 54 | 1, 2, 6 |
| newupper w = 3 … 6 | 7w − 4 | 6, 7, …, 7, 6 | 7w − 2 | w − 2 |
| width-2 SAT pool (73) | 9–10 | — | 11–15 | ≥ −1 |

- **SumSix is false at width 2**: the optimal 9-gate sorters (repo msb/machine, and 6 of the SAT pool's 9-gate circuits) have Σ D = 11 < 12, with D = (6, 5).
- **For w ≥ 3 it holds on every circuit held**: 4413 width-3 circuits (min Σ D = 18), plus all repo circuits for w = 3–8, where Σ D − 6w ranges 1 … 2w − 3.
- So the candidate must be stated for w ≥ 3, or as Σ D ≥ 6w − 1. The weaker form still gives max D ≥ 6 for every w ≥ 2: (6w − 1)/w > 5, so some pair has D ≥ 6.
- In all repo circuits the interior pairs give 7 (or 8 in msb). The weak pairs are the two ends (top 6, bottom 5–7).

### Break attempt
- No dedicated Σ D-minimising SAT run this round. The width-2 failure already breaks the w = 2 form.
- At width 3 the minimum over 4413 circuits, including the 717 resynthesised 18–20-gate ones, is exactly 18, attained at r = 17, 18, 19.
- At width 4 only the 4 repo circuits are available (Σ D = 26, 27, 26, 29 ≥ 24).

### Per-gate view (`lake exe pergate`, `perGate` in `CircTest.lean`)
For each gate: its role (`out` = computes a sorter output up to complement; `readsK` = reads inputs of K different pairs; `other`) and the number of pairs j whose best tie counts it.

| set | role / times counted |
|---|---|
| width 3, 17 gates (1915 circuits, 32555 gates) | out: once 11490; reads1: once 8848, twice 1093; reads2: twice 1481; other: 0× 94, once 9073, twice 476. **Never 3 times.** |
| width 2 pool (697 gates) | out: 0× 1, once 280, twice 11; reads1: once 148, twice 141; reads2: twice 52; other: once 31, twice 33 |
| machine w = 4 (24 gates) | out ×1: 8; reads1: once 7, twice 1; other: once 7, twice 1 |
| lsb w = 4 (25 gates) | out ×1: 8; reads1 ×1: 8; other: once 7, twice 2 |

- Σ_j D_j = Σ_gates (times counted). At width 3 almost every gate is counted exactly once. The 6 outputs are each counted exactly once.
- The excess over r comes from three kinds of gate counted twice: gates reading two different pairs (always counted twice: a direct reader at both ties); single-pair readers that are also cascade or twin gates at another pair; and "other" gates counted at two pairs.
- A double-counting proof of Σ D ≥ 6w would have to charge:
  - (i) every gate at least once, except the rare uncounted "other" gates (94 of 32555);
  - (ii) at least 1 + (#uncounted) double counts.
  On optimal width-3 circuits, Σ D − r = 1 or 2.

---

## Interior pairs, uncounted gates, the 6-circuit, exact loss, and the all-pairs attack

### Exact loss in the exes
`exactLoss n gs j c = classesOn n gs full − classesOn n gs (tieMask j c)` (`CircTest.lean`; same class rule as Astra's `astraRemaining`). `lake exe tradeoff` now prints it next to local D.
- Optimal width-3 circuits: exact loss = local D except at the top pair, where it is sometimes 1 higher (253 circuits: D = [6,7,6], loss = [7,7,6]).
- Astra's interior circuit (`circuits/astra_interior.json`, 36 gates): D = [12, 4, 16], exact loss = [14, 12, 17].

### (1) Interior pairs at width 4: 331 non-optimal circuits (`grow4.py`, window resynthesis of the repo 24/25-gate circuits)
| r | circuits | min D per pair (top … bottom) | min interior D | min max D | min exact loss per pair |
|---|---|---|---|---|---|
| 24 | 44 | 6, 7, 7, 5 | 7 | 7 | 6, 7, 7, 5 |
| 25 | 143 | 6, 6, 7, 5 | **6** | 7 | 6, 7, 7, 5 |
| 26 | 130 | 6, 7, 7, 5 | 7 | 7 | 6, 7, 7, 5 |
| 27 | 14 | 7, 7, 7, 7 | 7 | 8 | 8, 7, 7, 7 |

- In these resynthesised circuits the interior pairs stay at 6–7 locally (one r = 25 circuit at 6). These are near-optimal circuits only.
- Astra's construction shows the interior local count can be driven to 4 by masking with other levels' parities. That costs extra gates, and here it raises the end pairs to 12 and 16.
- SAT minimising the middle pair alone (`adv_deg_pair.py`, PAIRS=1, width 3, K = 5): r = 17 and r = 18 gave no answer in 1800 s.

### (2) The 94 uncounted gates (width 3, optimal)
`lake exe inspect`. **All are XOR gates (tt 6)** whose inputs are one pair-reader gate and one internal "other" gate.
Example: g = g4 ⊕ g5 with g4 internal and g5 reading two pairs. Under each pair's best tie neither input becomes constant and the two do not merge.

### (3) The 18-gate circuit with max D = 6
`[(0,1,6),(3,5,6),(2,3,6),(4,5,6),(1,6,4),(7,10,6),(7,8,4),(11,12,6),(5,13,6),(1,6,14),(6,14,2),(1,16,6),(9,17,4),(8,17,4),(2,19,6),(5,18,6),(9,21,6),(3,19,6)]` (tt indexed 2·va + vb).
- pair 0 (c = 0): gates 0, 4, 9, 11 (readers), 5, 10 (constant input);
- pair 1: gates 1, 2, 14, 17 (readers), 6, 13 (constant input);
- pair 2: gates 1, 3, 8, 15 (readers), 12, 16 (constant input).
Every pair is 4 direct readers + 2 constant-input successors, with no twin. Gate 1 (it reads pairs 1 and 2) is counted twice.

### All pairs ≤ 5 locally: the decisive test (in progress)
- Astra's trick fails for all pairs at once in its plain form. The masks a0 ⊕ b0 and a2 ⊕ b2 become **constant** under their own pair's tie, so every gate reading them is a constant-input gate. That is why its top and bottom counts are 12 and 16.
- A working construction needs masks that never become constant under a single tie, e.g. mixed parities such as a0 ⊕ a2 instead of a0 ⊕ b0, and no gate reading a mask together with its own unmasking partner.
- SAT (`adv_deg.py 3 r 5`, all pairs K = 5, distinct classes, every gate used): r = 24 and r = 30 started, 3600 s each. No result yet.
- Full `lake build` → `Build completed successfully (5883 jobs).`

---

## `¬ TwoKeyPairTieCount` is a theorem (bridge (b), (c) done)

Lean, standard axioms only (`#print axioms`: propext, Classical.choice, Quot.sound). Full `lake build` → `Build completed successfully (5893 jobs).`

- **`SortVsCheck.CircTest.not_twoKeyPairTieCount : ¬ TwoKeyPairTieCount`** (`AstraRefute.lean`).
  Corollaries (`AstraRefuteCor.lean`): `not_degSix`, `not_sumSix`, `not_interiorSix`.
- Bridge (`CircTestDer.lean`, general, for any gate list):
  - `zb`, `rowOf`, `zOf`: assignments ↔ rows. Variable 2l + i is `pos i l`. Proved: `zOf_rowOf`, `rowOf_zOf`, `rowOf_lt`.
  - `nodeF`: node functions from row evaluation. `nodeF_input`, `nodeF_gate` (via `fold_push_prefix`), `nodeF_table` (= the `Nat` tables, from step (a)).
  - `redChk` (computable reducedness: well-formed, tables bounded and non-constant, pairwise distinct up to complement), with `red_facts`, `cls_eq_of_fun`, `cls_zero_of_const`.
  - **`der_of_red : redChk (2m) gs = true → Theta.Der (SD m gs) gs.length (gD m gs) (opD m gs) (UD m gs) (VD m gs)`**. This is a normalising derivation: complement flags `cf` absorb gates that are 1 at the all-zero input. `sl_SD`: the family is SL.
  - **`degAtIdx_of_local`**: every `LocalDegen` gate of that derivation (under `embAt w j`) satisfies the table test `degAtIdx` (constant input or equal/complementary inputs on the tie cube).
  - Supporting lemmas: `tie_rows` (tie-cube rows are exactly images of `embAt`), `tieMask_testBit`, `constOn_of_bits`.
  - Dual: `dualGates`, `ttBit_dualTT`, `nodeF_dual`, `SD_dual : (SD m gs).image dual = SD m (dualGates gs)`.
- Concrete part, kernel `decide` on `Nat` tables, no `native_decide`:
  - `astra_red`, `astra_redD`: reducedness of the circuit and of its dual;
  - `astra_counts`: at most 5 table-degenerate gates per pair, in both;
  - `astra_tabs`, `astra_sorts`: the six outputs are gates 62, 63, 68, 69, 72, 73 exactly, checked against `sort2` on all 64 rows;
  - so `astra_wires` holds.
- The refutation instantiates `TwoKeyPairTieCount` at w = 1 with S = the circuit's family, its derivation `der_of_red`, and the dual derivation (rewritten through `SD_dual`). In either branch the 6-element set embeds into a filter of card ≤ 5.

Docstrings of `DegSix` (CircuitLayer.lean), `SumSix` (PairReaders.lean) and `TwoKeyPairTieCount` (TwoKeyReaderCount.lean) now cite the theorem. Nothing was deleted.

## Exact loss near the optimum (the remaining form of `one_lemma`)
Min over circuits of the best exact loss (max over j, c), from `lake exe tradeoff`:

| width | r − r_opt = 0 | 1 | 2 | 3 |
|---|---|---|---|---|
| 3 (r_opt = 17) | 7 (1915) | 7 (1298) | 7 (906) | 8 (294) |
| 4 (r_opt = 24) | 7 (46) | 7 (145) | 7 (130) | 8 (14) |

- **Every near-optimal circuit held has a pair tie with exact loss ≥ 7.**
- Per pair, the minima are top 6, interior 7, bottom 5 (width 3 and 4).
- Astra-style re-encodings raise exact loss (19–25), so they are not a threat to the exact form.
- The SAT attack on the exact form is the class-level adversary `adv2all.py 3 r 6` (every tie kills ≤ 6 classes). r = 17 and 18 gave no answer in 3600 s each (earlier round). The all-pairs local SAT runs were stopped as instructed.

## `¬ TwoKeyPairSixFrom1`, formal (AstraFiveRefute.lean)
`theorem SortVsCheck.CircTest.not_twoKeyPairSixFrom1 : ¬ TwoKeyPairSixFrom1`, with axioms `[propext, Classical.choice, Quot.sound]`.
Build line: `Build completed successfully (5911 jobs).` Commit 4dda637.
- Bridge for class loss (CircTestLoss.lean, general):
  - `card_le_N_res` / `length_le_N_res`: if a list of gate indices has restricted tables on the tie cube that are non-trivial (`resNontriv`: not constant, not ± an input) and pairwise distinct up to complement (`pairOK`), then its length is ≤ `N ((SD (w+2) gs).image (precomp (embAt w j)))`.
  - `N_SD_le : N (SD m gs) ≤ gs.length`.
- Concrete part (kernel `decide`, literal tables `fiveT`, `fiveTD`):
  - `five_red`, `five_redD` (reducedness gives WF);
  - `five_T`, `five_TD` (evalC equals the literal);
  - `five_reps`, `five_repsD`: for each j < 3, there are 219 representatives with all checks passing;
  - `five_tabs`, `five_sorts`: the outputs are gates 0, 1, 220–223.
- Proof: N S ≤ 224, and the restricted family (tie at 0 on S, or tie at 1 via dual through `SD_dual`) has N ≥ 219. So no tie drops 6.
- The `TwoKeyPairSixFrom1` docstring (PairTie.lean) now cites the theorem.

## Size-aware exact-loss data, width 3 (lake exe grow; data/core/twokey6/grow/)
`lake exe grow N W RMAX RUNS SEED ITERS FILE...` prints, for each circuit: r, the exact loss at all six ties (j, c), and the kind of each lost class. Set `DIAG=1` for the per-node list. Kinds:
- out: a level-j output;
- rd: reads a_j or b_j;
- X: equals a level-j output ⊕ a literal, up to sign;
- cs: has a parent that is constant on the tie;
- eq: its parents are equal up to sign on the tie;
- nl: none of these (non-local merge).

**Held circuits** (held_w3.out, held_w4.out; summary via summ.awk). Min over circuits of max-tie loss; the totals are kinds at each circuit's worst tie:

| width | r | circuits | min max-tie loss | worst-tie kinds out/rd/X/cs/eq/nl | circuits with ≥ 3 readers |
|---|---|---|---|---|---|
| 3 | 17 | 1919 | 7 | 3838/4736/1663/2926/16/255 | 955 |
| 3 | 18 | 1299 | 7 | 2598/3555/802/2537/132/196 | 781 |
| 3 | 19 | 908 | 7 | 1816/2768/521/2140/117/286 | 645 |
| 3 | 20 | 294 | 8 | 588/948/174/852/44/124 | 225 |
| 3 | 20 (astraSmall) | 1 | 8 — losses (8,8,5,5,7,7) | top: 2/2/0/4/0/0 | – |
| 3 | 74 (all_pairs) | 1 | 25 | 2/3/0/0/0/20 | – |
| 3 | 128 (exact_middle) | 1 | 65 | – | – |
| 3 | 224 (astraFive) | 1 | **5** — 2/2/1/0/0/0 at every tie | – | – |
| 4 | 24 / 25 / 26 / 27 | 47 / 145 / 131 / 15 | 7 / 7 / 7 / 8 | e.g. r=25: 290/352/56/322/2/61 | – |

- The sixth class and beyond, at the worst tie, is mostly **constant successor**, then X, then non-local, then third reader.
- In astraSmall:
  - the middle 5 is out 2 + readers x, y + swap (X);
  - the top 8 is 4 readers (2 of them outputs) + 4 cs (x, y and the T/G-masked gates 18, 19);
  - the bottom 7 is out 2 + rd 2 + X + cs 2 (x⊕L and M, with L = c∧¬d constant on the tie).

**Growth by function-preserving moves gives nothing.** Moves tried:
- Astra share split: R = op(x, b) becomes t = x⊕y, op(t, b) ⊕ y·(c₁⊕b) (+3), or op(t, b) ⊕ y (+2);
- reroute: re-derive a gate from two other existing wires;
- prune dead gates, and dedupe wires equal to another wire up to sign.

Greedy and annealing (2 × 20 runs × 40k proposals, from all held r = 17–20 circuits, cap r ≤ 60), and 3 runs from astraSmall: max-tie loss never went below 7 from the optimal circuits, or below 8 from astraSmall, at any r up to 60. Reason: loss = |F| − |F restricted|. Adding a function never lowers it, so loss can only drop by removing functions, i.e. by redesigning beyond these moves.

**Structural obstruction found while hand-designing a bottom analogue of Astra's trick** (circuits/masked/m23.json, 23 gates, losses (10,10,9,9,8,8)):
- At the middle tie, every gate whose support lies in top-pair wires and middle readers x, y restricts to one of the 5 nontrivial two-variable top classes (T, G, H = ¬t∧u, AND, OR). So at most 5 such gates survive, and comparison prefixes like G2 = "top+middle greater" and T2 = "top+middle differ" are always lost (they restrict to G, T).
- The same holds at the bottom tie for gates on bottom readers plus top wires.
- In astraSmall, mux(A; x, L) needs 2 gates, and one of them is always lost at the bottom tie (it is cs or a duplicate). So the bottom stays ≥ 7 unless L itself is replaced by masked readers whose restrictions are new classes. The obvious masks (c⊕G, d⊕T), (c⊕T, d⊕G) and (c⊕A, d⊕T) each lose one more class (G∧¬T = 0, or two gates both restricting to H), or break the A'∧D swap identity.
- Conclusion: each gate must mix levels immediately. This is consistent with astraFive needing 224 gates.

**SAT (exact-loss encoding, adv2all.py / new adv_prefix.py with per-tie bounds and fixed gate tables):**
- `adv2all 3 r 6` (all ties ≤ 6): no answer at r = 17, 18 (3600 s each) or r = 20, 24 (41 min); r = 22, 28 were stopped.
- `adv_prefix 3 20 8,8,5,5,7,7` with astraSmall's 7 gate tables fixed (T, G, AND, OR, x, y, A), where a solution is known to exist: not solved in 20 min.
- So SAT cannot give the curve at r ≥ 20 here.

**Answer to "smallest r with all ties ≤ 6 / ≤ 5" at width 3:**
- ≤ 5: 224 (astraFive) is the only upper bound held.
- ≤ 6: no circuit with r < 224 is known to me.
- On held and grown circuits (r ≤ 60), the min max-tie loss is 7 (8 at r = 20 among the near-optimal ones).
- Lower side: the near-optimal data suggest ≥ 7 for r ≤ 19, but this is not exhaustive.
- The bound needs only N ≥ 14 at width 3. No data point comes close to threatening SixthClass at small r. The smallest circuit with max loss ≤ 7 is r = 17, with ≤ 6 or ≤ 5 unknown below 224.

## Astra's small all-tie circuits: lost kinds, shrinking, structure (width 3)
**Lost kinds** (`DIAG=1 lake exe grow 6 3 0 0 1 0 FILE`; kinds out/rd/X/cs/eq/nl). In every circuit below with max loss 5, each tie loses exactly **2 outputs + 2 readers + 1 X** (X = output ⊕ literal: the swap bit at non-top ties). There is no constant successor, equal-parents or non-local loss.

| circuit | r | losses (top, mid, bottom) | lost nodes, top / mid / bottom |
|---|---|---|---|
| shared_five | 39 | 5,5,5 | {6,7,8,10,14} / {8,11,34,35,36} / {9,12,42,43,44} |
| care_five | 26 | 5,5,5 | {6,7,8,10,16} / {8,12,21,22,23} / {9,26,29,30,31} |
| **careFive22 (new)** | **22** | 5,5,5 | {7,8,9,11,13} / {9,16,22,23,24} / {6,10,25,26,27} |
| care_six | 23 | 6,5,6 | top and bottom have 3 readers |
| twenty_six_loss | 20 | 6,5,5 | top has 3 readers (2/3/1) |

**New upper bound: 22 gates for all six ties ≤ 5.** `SortVsCheck/CareFive22.lean`, `careFive22_tables`: reduced, sorter, length 22, zero-preserving, 17 classes remain at every tie. `decide +kernel`, axioms `[propext, Classical.choice]`.
- It came from `lake exe grow shrink 6 3 5 …` on care_five (26 → 22), using Astra's care-set move:
  - replace gate i by a 1- or 2-gate expression over non-descendants that agrees with it only on the rows where flipping gate i changes an output;
  - relabel topologically, prune, dedupe; allow +1 temporary growth; keep max loss ≤ K.
- The circuit is in data/core/twokey6/grow/found/five_22n.json.
- Shrink runs from care_six (K=6) and twenty_six_loss (K=6) found nothing below 23 / 20 in about 15 min.
- Without care sets (exact column replacement only), shrinking from shared_five reached only 35 (K=5) and 33 (K=6).
- Further runs from careFive22 are going.

**Structure, the candidate SixthClass mechanism.** Let L_j be the set of gates lost at level j (both tie values; they coincide here).
- In every all-≤5 circuit (shared_five, compact_five, care_five, careFive22), |L_0 ∪ L_1 ∪ L_2| = **14**, with exactly **one** overlap: L_0 ∩ L_1 = {b ⊕ (t∧u)}. At the top tie this gate is a literal (kind X); at the middle tie it is a reader. L_2 is disjoint from both.
- In the max-6 circuits (care_six, twenty_six_loss), the union is 15 / 14 with top–middle overlap 2.
- Since N ≥ |∪ L_j|, losses (5,5,5) force N ≥ 15 − (overlaps). Hence N ≤ 13 = 6m−5 (m = 3) with all ties ≤ 5 requires **at least two gates each lost at two different levels**. Everything found has at most one.
- The shared gate is the only cross-level loss seen. It is a reader of a level-1 input XOR a top output, which goes trivial at the top tie. Non-adjacent levels and middle/bottom never share a lost gate in the data.
- Candidate lemma (general m): lost sets of distinct non-top levels are disjoint, and the top shares at most one gate with level 1. With PAIR_FIVE (≥ 5 per non-top level) and top ≥ 4, this gives N ≥ 5(m−1) + 4 − 1 = 5m − 2 from lost classes alone. For SixthClass that leaves ≥ m − 2 surviving classes to find (careFive22 has 8 = r − 14).
- Also: every input has exactly one non-output reader, except that the bottom pair may use one reader of both inputs (careFive22 node 6 = c ⊕ d). Each output is input ⊕ swap.

## LostSets (FiveAt / Disj / Surv) as computable checks (`lake exe grow lost N W FILE...`)
For each circuit and each value choice c with c₀ = 0, the exe prints:
- the per-level lost sets L_j(c_j), as `lostList` = the `lostGate` predicate of AstraLoss.lean (trivial, or equal up to complement to an earlier nontrivial restriction);
- FiveAt (every non-top |L_j| ≥ 5);
- the three Disj clauses: (i) non-top levels pairwise disjoint; (ii) top disjoint from levels ≥ 2; (iii) |L₀ ∩ L₁| ≤ 1;
- the overlapping gates, with their kind at each level;
- the never-lost count, against m − 2.

Logs: grow/lost_w3.out (4432 circuits), grow/lost_w4.out (340 circuits).

**Disj without the size hypothesis is false almost everywhere.** It holds (for every c) only on the five all-ties-5 circuits: care_five, careFive22, shared_five, compact_five, exact_five.

Clause pattern among value choices with FiveAt true:

| width | (i) only | (i)+(ii) | (i)+(iii) | (i)+(ii)+(iii) | (iii) only | (ii) only | (ii)+(iii) |
|---|---|---|---|---|---|---|---|
| 3 | 14092 | 1920 | 1311 | 348 | 23 | 12 | 2 |
| 4 | 2256 | 208 | 232 | 8 | 16 | 0 | 0 |

- **Clause (i), a gate lost at two non-top levels, is the typical failure.** Kinds of these doubly-lost gates (level j, level j'), top counts:
  - width 3: (rd, rd) 12912, (cs, rd) 8874, (cs, cs) 2333, (rd, cs) 370, then non-local combinations;
  - width 4: (cs, cs) 2552, (cs, rd) 1880, (rd, rd) 184.
- Typical shapes: a cross-level reader such as an XOR of inputs from two levels, or a constant successor of one level's reader that also reads another level.
- Smallest example: w3_17.json circuit 0 (r = 17), c = 000, losses (7,7,5). L₁ ∩ L₂ = {node 10} (cs at level 1, rd at level 2), L₀ ∩ L₁ = {17}, never-lost = 0.
- **Width 4, 28 gates (four_mask = chain_4):** losses (6,5,6,6). L₂ ∩ L₃ = {15} (a reader at both levels) violates (i), and |L₀ ∩ L₁| = 2 ({10 rd/rd, 11 X/rd}) violates (iii). So Disj fails at r = 28 = 7m.
- **care_six (23) and twenty_six_loss (20) violate only clause (iii)**, |L₀ ∩ L₁| = 2: the two gates are a reader of level 1 that also reads the top (kind rd/rd) and b ⊕ (t∧u) (X/rd). Clauses (i) and (ii) hold there.
- **Surv** (never-lost ≥ m − 2) fails on 4108/4432 width-3 and 337/340 width-4 circuits; most have never-lost = 0. On Astra-type circuits never-lost is large: 8 (careFive22, care_six, four_mask), 12 (care_five), 6 (twenty_six_loss).
- **The size hypothesis N ≤ 6m − 5 holds for no circuit held.** (Correction: Cell32Fourteen is `SortFamBound 3 2 14`, three keys at width 2. Two-key width-3 N ≥ 14 is still open, so at m = 3 the hypothesis is not known to be vacuous; but every circuit held has N ≥ 17.) At m = 4, every circuit has N ≥ 24 > 19. The data therefore say nothing about Disj/Surv under the hypothesis. They say only that both fail without it, already at the smallest sizes (r = 17 at width 3, r = 24 at width 4).

**Hunting violations:** the smallest violators of both Disj and Surv are the optimal circuits themselves (r = 17 / 24, FiveAt true). Shrinking cannot go below optimal, so there is nothing smaller to find. No sorter satisfying the size hypothesis is known at m = 3 (minimum known 17) or m = 4 (minimum known 24).

## S4, non-top-five sizes, prefix carriers (widths 3–8)
**(a) S4 holds on every held circuit.** Every non-top tie with exact loss 5 (3869 ties at width 3, 185 at width 4, 5/4/2/5 at widths 5–8, over optimal, near-optimal, repo, long, Astra and chain circuits) loses exactly **2 outputs + 2 readers + 1 swap**. There are no exceptions.
- The swap is an output ⊕ literal (kind X). In four bottom-level cases (r = 17, 25, 33, 41) it also reads the pair's inputs directly (new kind rd∧X); the classifier first counted these as a third reader.
- Never seen in a loss-5 non-top tie: a constant successor, equal parents, or a non-local merge.

**(b) Smallest sizes with every non-top tie ≤ 5.** Constraint: non-top ≤ 5 only, top free.

| m | 6m−4 | 7m−4 | best non-top-5 size | how |
|---|---|---|---|---|
| 3 | 14 | 17 | **18** (top 7) | **NonTopFive18.lean** `nonTopFive18_tables`, kernel-checked, axioms propext and Classical.choice |
| 3 (all ties ≤ 5) | | | **22** | CareFive22.lean |
| 4 | 20 | 24 | none found; best non-top max is 6 | four_mask/chain_4 (28) are (6,5,6,6); repair (care-set steepest descent, r ≤ 36) gives r = 29 with (6,5,6,5) |
| 5–8 | 26/32/38/44 | 31/38/45/52 | none found; chain_m (8m−4) have non-top max 6 | repair from chain_5 is stuck at (6,5,6,6,6), r = 36 |

- NonTopFive18 came from `grow shrink 6 3 5 … 99` on twenty_six_loss (20 → 18).
- At width 3, near-optimal circuits (r = 17–19) have non-top max ≥ 7 in all held data. So non-top 5 at width 3 costs at most +1 over the optimum of 17.
- At width ≥ 4, every circuit held has an interior level (j ≥ 2) or the bottom at 6. The search methods tried (annealing and steepest descent over care-set replacements) do not remove it.

**(c) Which classes carry the prefix comparison, and what the tie does to them.**
- In every Astra-type circuit, one **selector class** carries the whole prefix comparison: careFive22 node 21, twenty_six_loss node 18, four_mask/chain node 25 ("less").
  - When the higher prefixes differ, it is the strict comparison; when they tie, it is a lower bit.
  - Every non-top swap is diff_j ∧ ±selector.
- **The selector survives every tie** (it is never in a lost set). On the level-j tie its restriction is the comparison with level j deleted, still nontrivial and distinct.
- What breaks at width ≥ 4 is the **parity accumulator** that feeds the selector. In chain/four_mask, level 2 loses
  {13 = c⊕d (rd), **14 = (c⊕d) ⊕ mask (cs)**, 15 = d⊕f (rd), 29 swap, 30, 31 out} = 6.
  On the level-2 tie, diff₂ = c⊕d is constant, so the accumulator 14 collapses to mask, which already exists. That is the sixth class at interior levels.
- The same mechanism (accumulator = diff_j ⊕ previous) gives 6 at every level 2…m−2 in chain_5…chain_8. The bottom's sixth is a third reader (15 = d⊕f reads both levels 2 and 3; this is also the L₂ ∩ L₃ overlap that breaks Disj (i)).
- Width 3 avoids this because its only interior level is level 1, whose diff is masked (x = u⊕a, y = b⊕(t∧u)). The selector is fed by masked wires, never by a raw diff_j ⊕ accumulator.
- **Candidate statement for the atom:** at an interior level j ≥ 2, any class that combines diff_j with an earlier prefix class becomes a constant successor or a duplicate on the level-j tie, unless the level-j inputs are masked by a top-prefix class as at level 1.

## BlockSix 2 / 3, computational (`lake exe grow block N W A FILE...`)
For every block of A adjacent levels (start j, all 2^A tie-value combinations), the exe computes:
- the exact block loss N(S) − N(S restricted to a_l = b_l = c_l for l in the block), over all rows;
- the kinds of the lost classes: block outputs / block readers / swap (output ⊕ literal) / cs / eq / nl / reader∧swap.

A counterexample to BlockSix A needs **every** block, top or non-top, to lose < 6A. The table reports the minimum over circuits of the maximum block loss. Logs: grow/block_w{3..6}_a{2,3}.out, grow/block_w3_a2_astra.out.

| width | A | target 6A | circuits | min over circuits of max block loss (at r) | min top-block max | min non-top-block max | circuits below target |
|---|---|---|---|---|---|---|---|
| 3 | 2 | 12 | 4434 | 13 (r = 17) | 13 | 13 | 0 |
| 4 | 2 | 12 | 341 | 14 (r = 24) | 13 | 14 | 0 |
| 4 | 3 | 18 | 341 | 20 (r = 24) | 20 | 20 | 0 |
| 5 | 2 | 12 | 7 | 14 (r = 31) | 13 | 14 | 0 |
| 5 | 3 | 18 | 7 | 21 (r = 31) | 21 | 21 | 0 |
| 6 | 2 | 12 | 7 | 14 (r = 38) | 13 | 14 | 0 |
| 6 | 3 | 18 | 7 | 21 (r = 38) | 20 | 21 | 0 |

Notes:
- Width 3 with A = 3 is excluded (it would need m = 0). Width 3 with A = 2 leaves a width-1 residual, so block loss ≈ N − 3; Astra's circuits are far above target (careFive22 18, nonTopFive18 14, care_six 19).
- Widths 5–6 use only the chain/long/repo circuits held (7 each).
- **Search (care-set annealing; objective 10·max block loss + sum, r ≤ 34, width 4, 3 runs × ~35 min):** best max block loss 14 for A = 2 and 20 for A = 3. Nothing below the optimal-circuit values; nowhere near 12 or 18.
- The margin over target in the data is +2 for A = 2 and +2 or +3 for A = 3.

Lost kinds at the worst block, averaged over the circuits attaining the minimum:

| width, A | out | readers | swap | cs | nl | reader∧swap |
|---|---|---|---|---|---|---|
| 4, A=2 (r = 24, loss 14) | 4.0 | 3.7 | 1.6 | 3.9 | 0.4 | 0.4 |
| 4, A=3 (r = 24, loss 20) | 6.0 | 5.7 | 2.0 | 5.9 | 0 | 0.5 |
| 5, A=2 (r = 31, loss 14) | 4 | 4 | 2 | 4 | 0 | 0 |
| 6, A=3 (r = 38, loss 21) | 6 | 6 | 3 | 6 | 0 | 0 |

Per block level the pattern is 2 outputs + 2 readers + 1 swap + 2 constant successors ≈ 7 per level, i.e. 14 for A = 2 and 21 for A = 3. The constant successors are the carry/selector gates fed by the block's readers (the parity/diff accumulators of the previous section). Equal-parents and non-local losses are rare.

## Deep ties: reader shapes, C-const vs C-masked (`lake exe grow deep N W FILE...`)
For each deep tie (level j ≥ 2, both values), the exe prints:
- every reader of a_j / b_j with its shape: R1 = reads both, R2 = AND-type, R3 = XOR with a non-level-j co-input, plus outputs separately;
- what each reader restricts to: constant, ± an existing node, or new;
- each loss outside out/rd/swap, tagged **C-const** (a parent is a non-output reader that went constant), **C-masked** (all non-output readers are R3), or other.

Logs: grow/deep_w{4..8}.out; summary script grow/deepsumm.py.

| width | deep ties | loss distribution | all-R3 ties | source of the 6th+ class at loss ≥ 6 ties |
|---|---|---|---|---|
| 4 | 1364 | 5:181, 6:216, 7:706, 8:221, 9:40 | **0** | C-const 842, C-const+other 293, third reader 23, other 16, S4-kinds only 9 |
| 5 | 42 | 5:3, 6:7, 7:18, 8:14 | 0 | C-const(+other) 37, third reader 2 |
| 6 | 56 | 5:2, 6:10, 7:24, 8:20 | 0 | C-const(+other) 50, third reader 4 |
| 7 | 50 | 6:10, 7:22, 8:18 | 0 | C-const(+other) 48, third reader 2 |
| 8 | 96 | 5:3, 6:15, 7:56, 8:22 | 0 | C-const(+other) 91, third reader 2 |

- **No deep tie in any held circuit has all readers XOR-masked.** Every deep tie has an R1 (both-reader, typically diff_j) or an R2 reader.
- The common non-output reader sets are {R1, R2} (width 4: 750), {R1, R1} (398), {R1, R3} and {R1, R2, R3}.
- **Every deep tie with loss 5 is at the bottom level** (width 4: 181, all level 3; widths 5, 6, 8: level m−1).
- No interior deep level (2 ≤ j ≤ m−2) loses ≤ 5 in any held circuit.
- At loss-6 interior ties the sixth class is a **C-const successor**: a gate fed by diff_j (R1, constant on the tie). For example, the four_mask accumulator 14 = diff₂ ⊕ mask.
- At the bottom, the sixth is a third reader (four_mask 15 = d⊕f, read at levels 2 and 3).
- So C-masked has no instance to test yet. All data sixths are C-const or third reader.

## **DeepSix is false** (DeepSixRefute.lean)
`theorem SortVsCheck.CircTest.not_deepSix : ¬ DeepSix`, with axioms `[propext, Classical.choice, Quot.sound]`.
Full build: `Build completed successfully (5951 jobs).` The DeepSix docstring now cites it. DeepSixSmall is unaffected: N = 28 > 6·4 − 5.

**Witness `deepFive4`.** 28 gates, width 4, reduced. Exact losses by level, both values: top 8, level 1 9, **level 2 5, level 3 5**. Lost sets:
- level 2: {17, 18 readers; 27 swap; 28, 31 outputs};
- level 3: {8 = e⊕f (R1, both-reader); 21 reader; 29 swap; 30, 32 outputs}.

So both deep levels have exactly the S4 five, and the cost moves to the top (8) and level 1 (9, with 4 constant successors).
- Level-2 readers are **XOR-masked**: 17 = c ⊕ g16 and 18 = d ⊕ 17. Under the tie both restrict to ±g16; that is all-R3 at level 2.
- So C-masked fails as stated (no sixth class at a deep level with all readers masked). The masking prefix class g16 survives the level-2 tie.
- How it was found: `DEEP=2 lake exe grow anneal 8 4 60 …` from w4_grow_e1_k3_s2 circuit 0 (24 gates). The objective was max loss over levels ≥ 2 plus a penalty unless every non-output level-2 reader is XOR with a non-level-2 co-input and the co-inputs differ.
- A second witness at 31 gates (from four_mask) has deep losses 5/5 too: grow/found/deep5_w4_bn.json.
- Without the mask penalty (DEEP=1) the same annealer stays at deep max 6 (from four_mask) or 7 (from optimal circuits). Forcing the masked readers is what breaks it.
- Files: grow/found/deep5_w4_an.json (normalized), logs grow/deep4_*.out.
- The proof is the same bridge as not_twoKeyPairSixFrom1, at w = 2: 23 representative classes at each deep tie for the circuit and its dual, wires for all 8 outputs checked on 256 rows.

**Consequence for long keys.** At width 4 the "deep" levels can be made to lose only the S4 five, at the price of larger top/level-1 losses (8, 9). Any long-key argument has to charge those, i.e. work with a sum over levels or with block losses, not a single deep tie. The width-5 attack (DEEP=1 and DEEP=2 from chain_5) is running.
- Blocks on deepFive4:
  - 2-blocks: top block (levels 0–1) 17, block (1,2) 16, **deep block (2,3) 10–11 < 12**;
  - 3-blocks: 23–24 ≥ 18.
  - BlockSix 2/3 still hold here because they only need some block ≥ 6a. But a "deep block of two loses ≥ 12" statement would be false.

## Isolation (`lake exe grow iso N W FILE...`)
A level j is *isolated* at value c if no **dead** gate (constant on the tie cube) has a directed path to an output gate of another level. Logs: grow/iso_w{3..7}.out; summary grow/isosumm.py. Width 8 timed out.

Ties per (level class, isolated) and their loss histogram:

| width | level class | isolated | not isolated |
|---|---|---|---|
| 3 | level 1 | 5:22, 8:25, 9:5, larger: 4 | 6:2, 7:5936, 8:1852, … |
| 3 | bottom | **5:3851**, 6:2381, 7:739, … | 6:921, 7:434, … |
| 3 | top | 6:158, … | **5:10**, 6:5059, … |
| 4 | level 1 | 5:4 | 6:3, 7:511, … |
| 4 | interior deep (level 2) | **5:4** (deepFive4 and the 31-gate witness) | 6:4, 7:480, 8:158, 9:40 |
| 4 | bottom | 5:185, 6:40, 7:15 | 6:172, 7:211, 8:63 |
| 5–7 | level 1 | 5:2 each (chain) | 7, 8 |
| 5–7 | interior deep | none | 6–8 |
| 5–7 | bottom | 5:3/2/0, 6:… | 6–8 |

- **"Non-top level, not isolated ⇒ loss ≥ 6" has no counterexample in the data** (0 cases, widths 3–7).
- **At the top it fails:** 10 non-isolated top ties lose 5 (careFive22, care_five, …; the top output AND(t,u) feeds the level-1 masks).
- The converse fails too: isolated ties with loss 6–9 are common.
- Isolated interior deep levels occur **only** in the DeepSix witnesses. deepFive4 has levels 2 and 3 isolated at both values, with dead gates {27, 28, 31} and {8, 29, 30, 32}. So the width-4 sorter with level 2 isolated already exists, and its level-2 loss is 5.

## Forced-mask attack on blocks (BlockSix 2), width 4
Objective: maximum block-of-2 loss over all blocks and tie vectors (the prover's choice), +30 per non-masked reader at every level (`BLOCK=2 MASKALL=1`; also MASKALL=0). r ≤ 80, seeded from deepFive4 and the 31-gate witness, 3 runs × ~35 min.
- **Floor reached: 14** (r = 24–26). It never went below 14, so BlockSix 2 is unbroken.
- The best circuit (25 gates, grow/found/deep5_w4_25n.json) has block losses top (0,1) 14, (1,2) 12, (2,3) 12–14.
- It is **also a smaller DeepSix witness**: single-tie losses (7,7,5,5) at 25 gates (not kernel-checked; deepFive4 is).
- **Block (1,2), the lowest at exactly 12:** 4 outputs + 4 readers + 2 swaps + **2 constant successors**. The 11th and 12th classes are constant successors of the block's readers that reach the deep levels.
- **Top block (14):** 4 outputs + 2 readers + 1 swap + 6 constant successors + 1 reader∧swap.
- So the floor 12 is set by the constant successors at the block boundary, which no run removed.
- Width 5 and the block-of-3 attack: not run yet.
- **Width 5, block of 2** (`BLOCK=2 MASKALL=1`, from chain_5, ~20 min): floor **14** (r = 33).
- **Width 4, block of 3** (`BLOCK=3`, MASKALL 1 and 0, from deepFive4 and the 25-gate circuit, ~20 min): floor **20** (r = 24), against target 18.
- These runs continue with logs in the scratchpad; the copies here are snapshots. No block statement has been broken.

## **TopFiveAny is false** (TopFiveRefute.lean), and so are TwoKeyThinMaskedOpen and TwoKeyAM0OpenAdaptive
Theorems, each with axioms `[propext, Classical.choice, Quot.sound]`:
- `SortVsCheck.CircTest.not_topFiveAny : ¬ TopFiveAny`;
- `not_twoKeyThinMaskedOpen : ¬ TwoKeyThinMaskedOpen`, via `topFiveAny_of_thinMasked`;
- `not_twoKeyAM0OpenAdaptive : ¬ TwoKeyAM0OpenAdaptive`, via `topFiveAny_of_adaptive`.

Full build: `Build completed successfully (5993 jobs).` The three definitions' docstrings now cite these.

**Witness `topFour3`.** 21 gates, width 3, reduced (grow/found/top4_w3n.json). Exact losses (top, level 1, bottom) = (4, 9, 8) at both values.
- The top tie loses exactly the two top outputs t∧u, t∨u and the two **masked top readers t ⊕ c, u ⊕ c** (masked by the bottom input c). There is no swap class, and no other loss.
- So the proved step4 bound (top ≥ 4) is tight.
- Found by `OBJ=top lake exe grow anneal 6 3 60 …` from careFive22 in under 10 minutes.
- **New bridge piece:** CircTestLossC.lean gives the class-loss bridge at either tie value, taking `embIns (w+1) c j` directly: `tieMask_testBitC`, `tie_rowsC`, `card_le_N_resC`, `length_le_N_resC`. TopFiveAny uses value-1 ties directly, not via dual, so this was needed.
- Consequence: the route `topBlock2_of_midSeqMax` (which needs TopFiveAny) is dead as stated.

**MidSeqMax data and search** (`lake exe grow mid N W FILE...` prints top losses, level-1 losses, K = min level-1 loss, and the max over c0 of block loss at the minimising c1):
- In held data, **level-1 best loss exactly 6 does occur**: w3_18 (lvl1 (8,6), residual top loss 8), w3_19 (6,7; residual 9), w4_grow_e1_k4_s3 (7,6; residual 8), w4_grow_e2_k3_s4 (6,7; residual 10). Min residual at K = 6 is **8 (need < 6)**.
- At K = 5: width 3 has 11 circuits with min residual 9 (need < 7); widths 4–6 have min residual 12.
- Annealing (`OBJ=mid6` from care_six, `OBJ=mid5` from careFive22, ~10 min each): best block-max 13 at K = 6 (residual 7) and 14 at K = 5 (residual 9). **MidSeqMax 5 and 6 are unbroken.**
- `OBJ=top` at width 2 (from w2_pool): floor 5, so TopFiveAny holds on all width-2 circuits found. The refutation is at width 3.

## **TwoKeyTopSix is false** (TopSixRefute.lean)
`theorem SortVsCheck.CircTest.not_twoKeyTopSix : ¬ TwoKeyTopSix`, with axioms `[propext, Classical.choice, Quot.sound]`.
Full build: `Build completed successfully (5997 jobs).` The docstring now cites it. `topBlock3_of_topSix` and `strictSeparation_three_of_topSix_block22` now rest on a false hypothesis.

**Witness `topFive4`.** 28 gates, width 4, reduced (grow/found/top5_w4n.json). Exact losses by level, both values: (5, 7, 7, 6/5). The top tie loses exactly:
- 9 = t ⊕ u (both-reader, constant);
- 13 = t ∧ u and 14 = 13 ∨ 9 (= t ∨ u), the outputs;
- **17 = u ⊕ g16** (masked top reader);
- 22 = ¬(t⊕u) ∧ g20 (constant successor).
So 2 outputs + 2 readers + 1 constant successor; the masked reader replaces the second raw reader.

- Found by `OBJ=top lake exe grow anneal 8 4 60 …` from four_mask in under 10 minutes. The run from deepFive4 stays at 6.
- Proof: the original class-loss bridge at j = 0 for the circuit and its dual (23 representatives each), with `embAt_zero` to match `emb0`.
- Width 5 OBJ=top: not run yet.

## MidSeq 7 / MidSeqMax 7 attack (width 4)
`OBJ=mid7` (level-1 best loss exactly 7, minimise the max over c0 of block loss), from the 25-gate deep-5 circuit, ~10 min: best block loss 13, residual top loss 6. A counterexample needs a block < 12, i.e. residual ≤ 4. **Unbroken.** No width-4 circuit with a topFour3-like residual has been built yet.

## Size minimisation under hiding constraints — STOPPED (partial, unfinished)
Stopped at the user's request; no search is running. Method: `KLEVELS=c0,c1,… lake exe grow shrink N W 99 3000 7 FILE 0` (care-set shrink, per-level max-loss caps). Logs: grow/size/.

| width | constraint | smallest r found | status |
|---|---|---|---|
| 3 | top ≤ 4 | 20 (from topFour3, 21) | finished |
| 3 | top ≤ 5 | 19 | finished |
| 3 | top ≤ 5 and level 1 ≤ 5 | 22 (careFive22, no gain) | finished |
| 4 | none | 24 (known optimum) | unfinished |
| 4 | top ≤ 4 | 30 (from blockTen4, 36) | unfinished |
| 4 | top ≤ 5, level 1 ≤ 6 | 28 | unfinished |

Not run or not finished: width 4 with top ≤ 5; width 5 (from hid5); pure size at width 3.

None is near N ≤ 6·width − 5 (< 14 at width 3, < 20 at width 4).
