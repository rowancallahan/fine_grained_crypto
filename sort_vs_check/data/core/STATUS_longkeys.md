# STATUS: long-key data, three-key sorter (k2 lead) — 2026-12-20

Tools are in `data/longkeys/`:
- `long.py`: peel and span measures;
- `gadgets.py`: exact synthesis of level gadgets;
- `rs.py`: local resynthesis.

Raw outputs: `long_{8,16,32,64}.json`, `long_16_rs.json`, `rs_*.log`, `g12_13.log`, `g123_20.log`.

## Circuits

| w | size | source |
|---|---|---|
| 8 / 16 / 32 | 156 / 324 / 660 = 21w − 12 | stored `data/machine/circuits/sort_3_w.json` |
| 64 | 1338 = 21w − 6 | `programs.sorter_from_network` + `simplify`; no stored file. The −6 vs −12 gap is a top-level edge effect only. |
| 16 | **323 = 21w − 13** | new best at (3,16): resynthesis of the stored 324 (`rs_3_16.json`, verified by `resynth`). The saving is at the top level; the slope is unchanged. |

## Method

- **Gate class** = a distinct non-constant gate function up to complement that is not equal to an input literal.
- Functions are compared on M = 8192 structured samples: the keys share random-length MSB prefixes, with roles permuted, so all 13 order types and every deciding level occur.
- The sample counts can only under-count classes (two functions agreeing on every sample get merged). The counts at the full circuit equal the gate counts exactly.

## (a) Peel: classes killed per level

Levels are tied (all three bits = 0, or all = 1) one at a time after the higher levels (top peel) or lower levels (bottom peel) are already tied.

| circuit | middle levels (top0 / top1 / bottom0 / bottom1) | ends |
|---|---|---|
| every circuit above, w = 8..64 | **exactly 21 at every middle level, in all four peels** | top: 18, 12; bottom: 15/18 first, 12–15 last |
| checker `checker_ripple(3,16)`, 123 gates = 8w − 5 | **exactly 8 at every level** | last 3 |

## (b) Span

| w | gates on > 1 level (structural cone) | single-level gates | gates that are functions of the full order type of (a,b,c) |
|---|---|---|---|
| 8 | 131 | 25 | 0 |
| 16 | 283 | 41 | 0 |
| 32 | 587 | 73 | 0 |
| 64 (generated) | 1273 | 65 | 3 (the three swap controls) |

- **Single-level gates:** 2w + 9 in the stored circuits, essentially only the level XORs.
- **Order-type functions:** the stored circuits fold each comparator's top-level compare into its swap, so no wire equals a whole-key comparison. The generated circuit has exactly the three swap controls.
- **Consequence:** in all circuits, every non-XOR gate depends on several levels through the carry or swap control.

## (c) Middle-level gadgets

The level-local interface: carries r_k and swap controls s_k are free inputs. UNSAT at size s implies UNSAT below (pad with dead gates), so one call per size suffices.

| gadget | inputs → outputs | standard | result |
|---|---|---|---|
| one comparator level, g1 | a, b, r, s → r′, a′, b′ | 7 | **exactly 7** (6 UNSAT in 0.1 s; 7 SAT) |
| two chained comparators, g12 | 7 → 5 | 14 | size 13: TIMEOUT after 3600 s (open) |
| all three comparators of one level, g123 | 9 → 6 | 21 | size 20: see the final line below |

**Random-window resynthesis** (windows ≤ 10–12 gates, ≤ 8 inputs, exact on all window-input patterns, 60 min each):
- w = 8: no gain (156).
- w = 16: 324 → 323, at the top level only.
- No middle-level improvement was found, and no circuit with slope below 21 was found.

## Answer to the question

- **Empirically, yes.** Every sorter circuit I can produce costs 21 per middle level, by every measure:
  - gates per level;
  - classes killed by a tie (top or bottom peel, value 0 or 1);
  - the exact single-comparator gadget (7 × 3).
  
  The checker costs 8 per level by the same peel measure.
- **The quantity that stays ≥ 9 per level in every circuit produced:** the number of classes killed when one middle level is tied after its neighbours are already tied. It is 21 in all sorters here and 8 in the checker.
- **Provably, no.** The only proved per-level bound is 7 (`widthStep_three_seven`: a tie kills ≥ 7 classes). Raising it to ≥ 9 would give sorter ≥ 9w − O(1) > 8w − 5, which is exactly a strict separation for all large w. The data give no handle on why a tie must kill 9.
- **Not done:**
  - no non-comparator-network construction at large w (a rank-based design with the parity trick counts 12 + 11 = 23 per level, which is worse);
  - g12 at size 13 is undecided.

**Three-key follow-up.**
- g123 at size 20: TIMEOUT after 7200 s (`exact.synth`).
- g12 at size 13: TIMEOUT again, this time with the symmetry-broken encoder `gsat.py` (3000 s).
- Both are open.

# Two keys — 2026-12-21

Target: two-key sorter ≥ 6m − 2 for m ≥ 4 (`TwoKeyTopSix.lean`). Verdict: **no counterexample found; nothing at slope below 7.**

## 1. Architectures

Exact gate counts after `simplify`, verified (`arch2.py`; circuits in `arch_<name>_<m>.json`).

| architecture | per level | sizes at m = 2, 3, 4, 8, 16, 32, 64 | formula (m ≥ 3) |
|---|---|---|---|
| stored best (`data/machine/circuits/sort_2_m`): LSB ripple with d = a⊕b shared by compare and XOR-swap, top compare folded into swap | 7 | 9, 17, 24, 52, 108, 220, — | **7m − 4** |
| `lsb_xorswap`: LSB ripple, carry r′ = r ⊕ (d ∧ (r ⊕ b)), swap e = d ∧ ¬s, a⊕e, b⊕e | 4 + 3 | 12, 19, 26, 54, 110, 222, 446 | 7m − 2 |
| `lsb_muxswap`: same compare, min by 3-gate mux, max = a⊕b⊕min (d not reused) | 4 + 4 | 14, 22, 30, 62, 126, 254, 510 | 8m − 2 |
| `msb_xorswap`: compare once MSB-first with states (eq, lt), XOR-swap | 5 + 3 | 11, 19, 27, 59, 124, 252, 508 | 8m − 4 |

- Sharing a⊕b between compare and swap is what gives 7. MSB-first comparison needs a 2-bit state and costs 5 per level.
- No architecture tried goes below 7m − O(1), so none comes near 6m − 2.

## 2. Peel

Same method as the three-key section, run on two-key circuits at m = 8, 16, 32, 64 (`long2_*.json`).

| circuit | middle levels (top0 / top1 / bottom0 / bottom1) | first top tie | last levels |
|---|---|---|---|
| stored 7m − 4 (m = 8, 16, 32) | **7 at every middle level** | 7 | 6, 4 |
| `lsb_xorswap` (m = 16, 64) | 7 | 7 | 8, 4 |
| `lsb_muxswap` | 8 | 8 | 10, 4 |
| `msb_xorswap` | 8 | 8 | 7, 4 |

- The minimum over all variants at a middle level is **7**. No middle tie kills fewer than 6, so the data are consistent with the target, with one class to spare.
- The final 4 is the residual one-bit sorter after every other level is tied; it is not a middle level.

## 3. Level gadgets (free carry r and swap control s)

| gadget | standard | result |
|---|---|---|
| one level: (a, b, r, s) → (r′, min, max) | 7 | **exactly 7**: 6 UNSAT in 0.1 s by both encoders |
| two adjacent levels: (a1, b1, a0, b0, r, s) → (r″, four outputs) | 14 | 13: TIMEOUT (`exact.synth` 3600 s; `gsat.py` 3000 s). 12: TIMEOUT (same budgets). **Open.** |

- Sharing across two levels is neither found nor excluded.
- One level is tight at 7, so within this interface a slope below 7 needs cross-level sharing. Whether two levels can be done in 13 is the open question.

## 4. Resynthesis

Random windows of ≤ 14 gates with ≤ 10 inputs, which can span adjacent levels:
- m = 8: 52 → 52 (60 min).
- m = 16: 108 → 108 (50 min).

No circuit under 7m − 4 was found, and none under 6m − 2.

## Answer

- The data support the target: every two-key circuit I can build has slope ≥ 7, and its middle ties kill ≥ 7.
- Nothing refutes 6m − 2, and nothing proves it.
- The decisive cheap experiment is the two-level gadget at 13. It timed out at 1 hour; a longer run, or a single-output projection of it, is the next step.

# Pair choice rule — 2026-12-21

**Question.** Is there a deterministic rule for (j, c) under which `degCount` (the `LocalDegen` count, `CircTest.lean`) is ≥ 6 on every two-key sorter of width ≥ 3?

**Answer from data: yes. The rule "j = 1, the second pair from the top" never fails.**

**Tool.**
- `SortVsCheck/PairRule.lean` holds the computable rules and the score `max_c degCount n gs j c`. The constant c stays existential, as in `TwoKeyPairTieCount`.
- `PairRuleMain.lean` is the exe `lake exe pairrule [-v] FILE…` (lakefile, not a default target). It asserts every circuit is a two-key sorter.
- Outputs: `data/longkeys/pairrule_small.out`, `pairrule_long.out`.

**Data.**
- All twokey6 sets: w3_17 / 18 / 19, s23plus*, w2_pool.
- All repo2 circuits (lsb, msb, machine, newupper, w ≤ 8).
- New long-key two-key circuits in `circuits/long/long_{3..8}.json`: machine 7m − 4, `lsb_xorswap` 7m − 2, `lsb_muxswap` 8m − 2, `msb_xorswap` 8m − 4, and the m = 8 resynthesis output. These are converted from `data/longkeys` to the interleaved layout; machine_4 is byte-identical to repo2's.
- Width ≥ 3: 4413 small-set circuits plus 39 repo/long circuits, m = 3..8.
- Run time: 4 s for the small sets, 7 min for the long sets (m = 8 means 2^16-row tables).

**Circuits scoring below 6 per rule** (width ≥ 3; "—" = none):

| rule | w3_17 (1915) | w3_18 (1066) | w3_19 (715) | s23plus (717) | long + repo2, m = 3..8 (39) | width 2 (pool 73 + repo 3) |
|---|---|---|---|---|---|---|
| top (j = 0) | — | 3 | 1 | 1 | — | 15 |
| bottom | 874 | 325 | 142 | 164 | 4 (msb w = 3..6, bottom 5) | 12 |
| **second (j = 1)** | **—** | **—** | **—** | **—** | **—** | 12 (= bottom at w = 2) |
| second lowest (j = w − 2) | — | — | — | — | — | 15 |
| max direct readers | — | — | — | 2 | — | 14 |
| pair of max-fan-out input | — | 3 | — | 1 | — | 15 |
| first both-reader | 30 | 5 | 8 | 4 | — | 1 |
| last both-reader | 176 | 72 | 41 | 48 | — | 17 |
| pair of first gate | 29 | 5 | 7 | 2 | — | 5 |
| max (constant gates with successor) | 177 | 20 | 8 | 7 | — | 8 |

- **Interior pairs.** At width 3, j = 1 is both "second" and "second lowest", and it is the only interior pair. For m ≥ 4, every interior pair scores 7 (7-slope circuits) or 8 (8-slope circuits) in every long-key circuit. The ends score 6 at the top and 5–7 at the bottom; msb has bottom 5.
  So "any interior pair" is the robust form on the data, and j = 1 is the simplest fixed instance.
- **Width 2** has no interior pair, and every rule fails on some circuit there. That is consistent with the statement's range w ≥ 3.
- **Caveat.** The long-key data are only 4 architectures (plus one resynthesis output that did not change the circuit). They are not adversarial. The width-3 sets are the broad evidence. The minimum of "second" over everything is 6, attained only at width 3.

**Lean.** `SortVsCheck/PairRuleProp.lean`:
- `TwoKeySecondPairCount` (OPEN): `TwoKeyPairTieCount` with the pair fixed to j = 1.
- `pairCount_of_second : TwoKeySecondPairCount → TwoKeyPairTieCount`.
- `strictSeparation_three_of_second`.
- `#print axioms SortVsCheck.strictSeparation_three_of_second` = [propext, Classical.choice, Quot.sound].
- Full `lake build` → "Build completed successfully (5887 jobs)".
- No new sorry. The files with sorry are the pre-existing Open.lean, Statements.lean and TheLemma.lean.

**Proof attempt.** Not proved; only the reduction to the fixed rule is formalised. What a proof must show at an interior pair, from the counted gates in the data:
- In the 7-slope circuits the 7 are four direct readers of a_1/b_1 (the XNOR, the carry XOR reading b, the two output XORs) plus three gates fed by the constant a_1 ⊕ b_1 (carry AND, swap AND, and one more).
- The proved 3 (unconditional) and 4 (family level) come from readers only. The missing step is a guaranteed pair of constant-successors.
- The interior position helps because the level has both a carry in and a carry out: a gate on (a_1, b_1) that turns constant must have a reader, since the carry chain passes through it. At the top that carry out is absent, which is why j = 0 fails at 5.
- This is a sketch, not a proof. The precise statement to attack is `TwoKeySecondPairCount`.

# Size-aware interior tie — 2026-12-21

**The fixed-rule Prop is refuted.** `TwoKeySecondPairCount` is false by `not_twoKeySecondPairCount`, which goes through Astra's `not_twoKeyPairTieCount`. The Prop is kept and marked REFUTED in `PairRuleProp.lean`. The data above remain size-aware evidence only.

## Lean: the size-aware statement and its consequence

`SortVsCheck/PairRuleProp.lean`:
- `InteriorSixSmall` (OPEN): a width-(w + 2) ≥ 3 two-key sorter family with N ≤ 6(w + 2) − 5 classes has exact loss ≥ 6 under the tie at j = 1, for c = 0 or c = 1.
- `noMinCex_of_interiorSixSmall : InteriorSixSmall → NoMinCex` (via `cex_loss_le_five`).
- `sixMinusFour_of_interiorSixSmall : InteriorSixSmall → SortFamBound 2 3 14 → ∀ m ≥ 3, SortFamBound 2 m (6m − 4)`. That is `one_lemma`, given the seed.
- `#print axioms` = [propext, Classical.choice, Quot.sound]. `lake build SortVsCheck.PairRuleProp` → "Build completed successfully (5542 jobs)".
- Astra's counterexamples (224 gates at width 3) are far above the size threshold, so they do not touch this Prop.
- **Caveat:** its hypothesis describes a counterexample to 6m − 4 itself. Every circuit we hold has N ≥ 7m − 4, so it is untestable on data. The testable proxy is the loss of circuits near the best size.

## Interior exact loss vs added gates

Exact loss here is `CircTest.exactLoss`, the class count; every number is re-measured in Lean by `lake exe interiorloss`.

**Base circuits** (`circuits/long/long_m.json`):

| m | machine 7m − 4 | lsb_xorswap 7m − 2 | lsb_muxswap 8m − 2 | msb_xorswap 8m − 4 |
|---|---|---|---|---|
| 3 | 7 | 7 | 8 | 8 |
| 4 | 7 | 7 | 8 | 8 |
| 5–7 | — | 7 | 8 | 8 |
| 8 | 7 (also the resynthesis output) | 7 | 8 | 8 |

**Inflation** (`data/longkeys/inflate.py`; outputs in `data/longkeys/inflate/`, Lean check in `interiorloss*.out`).
- Moves: replace a gate by an equivalent 2-gate sub-circuit over its inputs plus one other wire (+1 gate), optionally mixed with appended gates (`MODE=mix`).
- Each step is greedy: the best of 40–60 random moves, minimising max_c loss at j = 1.

| start | added gates k | min interior loss over all k |
|---|---|---|
| width 3, 4 optimal circuits (17 gates) | 0..40 | 7 |
| width 3, one optimal circuit | 0..200 (217 gates) | 7 |
| width 3, mixed moves | 0..60 | 7 |
| m = 3 machine and lsb | 0..40 | 7 |
| m = 4 machine and lsb | 0..30 | 7 |
| m = 5 lsb | 0..20 | 7 |
| m = 8 machine | 0..12 | 7 |

- **The curve is flat at 7, but that is an artifact of the move set.** Astra's `AstraSmall.lean` gives a 20-gate width-3 sorter (r_opt + 3) with interior loss 5 under both ties. The masked-reader construction below reproduces it and extends it to every m. So the interior pair has almost no slack.

## Masked readers at one interior pair, long keys (2026-12-21)

**Construction** (`data/longkeys/masked.py M J`): Astra's trick generalised to pair j of an m-bit two-key sorter.
- Above j: an MSB-first prefix comparison gives T = [prefix differs] and G = [prefix a > b], at 5 gates per level.
- Below j: the LSB-first carry L = [suffix a > b], at 4 gates per level.
- At j: masked readers x = a_j ⊕ G and y = b_j ⊕ T; A = x ⊕ y; M = L ⊕ (A ∧ (x ⊕ L)); D = G ⊕ (M ∧ ¬T) = [a > b].
- Swap with D; at j the swap is A ∧ D.
- Every circuit is verified exhaustively and simplified. Exact losses are measured in Lean (`lake exe interiorloss -all`; outputs in `data/longkeys/masked/loss_*.out`).

**Result:** the masked pair loses 5, pairs above it lose 8, pairs below it lose 7, the same at c = 0 and c = 1. Size r = 7m + j − 2.

| m | j | r | r − (7m − 4) | exact loss per pair, top..bottom (c = 0 = c = 1) |
|---|---|---|---|---|
| 3 | 1 | 20 | +3 | 8, **5**, 7 (equals Astra's (8,8), (5,5), (7,7)) |
| 4 | 1 | 27 | +3 | 8, **5**, 7, 7 |
| 4 | 2 | 28 | +4 | 8, 8, **5**, 7 |
| 6 | 1 | 41 | +3 | 8, **5**, 7, 7, 7, 7 |
| 6 | 4 | 44 | +6 | 8, 8, 8, 8, **5**, 7 |
| 8 | 1 | 55 | +3 | 8, **5**, 7, 7, 7, 7, 7, 7 |
| 8 | 6 | 60 | +8 | 8 × 6, **5**, 7 |

(Measured: every j at m = 3..6; j = 1, 3, 5 at m = 7; j = 1, 3, 6 at m = 8. All follow the same pattern.)

- **Neighbours go up only above the masked pair:** the MSB-chain levels lose 8 instead of 7, and pairs below stay at 7.
- **Cost per masked pair:** r/m = 7 + O(1)/m. Loss 5 at one chosen pair costs only +3 gates (j = 1), at every m. So a fixed-pair size-aware statement has essentially no slack at any length.

**Max-tie loss** (max over all 2m ties; a pair-choice counterexample needs ≤ 5 at every tie):

| m | smallest r found with max-tie loss ≤ 6 | ≤ 5 |
|---|---|---|
| 4 | none found | none found |
| 6 | none found | none found |
| 8 | none found | none found |

In every circuit built, the max-tie loss is 7 (plain 7-slope circuits) or 8 (masked circuits).

**Why the masking does not stack.**
- Masking pair i inside the MSB chain is tried by hand only: readers x = a_i ⊕ G and y = b_i ⊕ T feed T′ = T ∨ A and G′ = G ⊕ (¬T ∧ x ∧ ¬y).
- Under the tie, x, y, x ∧ ¬y, ¬T ∧ (·), G′ (merges with G), T′ (merges with T), the swap and two outputs die: 9.
- So a pair that also carries the prefix chain loses more, not less. Only the pair where the two chains meet is cheap.
- At width 3 Astra needed 128–224 gates (≈ 43–75 per level) to get 5 at all six ties.

**Reading for SixthClass.**
- Loss ≤ 5 at one pair is linear (+3 gates).
- Loss ≤ 5 at every pair has no linear-size construction known. The only examples are at width 3 with r ≈ 7–13 × r_opt.
- No construction here reaches max-tie ≤ 6 at any m. That is consistent with "small circuits (r ≤ 7m + O(1)) have some tie losing ≥ 6", with pair choice essential.
- This is evidence, not a bound: the constructions are hand-built, and no search over all-pair masking at m ≥ 4 was run.

## Long-key block route (2026-12-21, coordinator task; ASTRA_CHANNEL "long-key block route")

### (0) Are s(4) = 24 and s(5) = 31 certified? No.

s(m) = least class count of a two-key width-m sorter family.

| width | proved in Lean | solver (uncertified, CaDiCaL, no DRAT) | best known |
|---|---|---|---|
| 2 | ≥ 8 (`sortFamBound_two_4w`) | r=8 UNSAT, r=9 SAT ⇒ 9 | 9 |
| 3 | ≥ 12 (8 + 4) | r=13 (seed) runs never finished; ≥ 14 OPEN | 17 |
| 4 | ≥ 16 | none | 24 (stored `long_4`) |
| 5 | ≥ 20 | none | 31 (stdCirc 5) |

- Even s(3) ≥ 14 is open. Solver runs at width 3 near 13 gates did not finish in hours; width 4 at 23 gates (8 inputs, about 2× the gates) is out of reach for these encoders.
- A solver UNSAT also gives no Lean proof: it is uncertified, could only enter Lean via `native_decide` or a certified-proof import, and the step "SL family with N classes ⇒ circuit with N gates" exists only on paper.
- What it would take: s(4) ≥ 24 is the conjectured optimum 7m − 4 exactly at width 4. That is stronger than `one_lemma` at width 4 (20).
- Smallest usable base for Superadd (`sixMinusFour_of_superadd_window`):
  - a ≤ 3 is impossible, because s(3) ≤ 17 < 18.
  - a = 4 needs s(4) = 24 exactly.
  - a = 5 needs s(5) ≥ 30 (slack 1) plus 6m − 4 on five consecutive widths.
  - Each of these is open and harder than anything certified so far.

### (3) Lean: `SortVsCheck/BlockRoute.lean` (root-imported)

- `Superadd` (OPEN): `∀ a b A B, 1 ≤ a → 1 ≤ b → SortFamBound 2 a A → SortFamBound 2 b B → SortFamBound 2 (a+b) (A+B)`.
- `BlockSix a` (OPEN): `∀ m ≥ 1, ∀ S`, a sorter family at width m+a with `N S + 5 ≤ 6(m+a)` has some width-m sorter family S' with `N S' + 6a ≤ N S`.
  - The intended S' is the top-a block tie.
  - This existential form is weaker than the concrete block-tie form. The concrete form is not formalised.
- Proved:
  - `sixMinusFour_of_blockSix`: `BlockSix a → 1 ≤ a → 1 ≤ M0 → (6m − 4 on widths M0..M0+a−1) → ∀ m ≥ M0, SortFamBound 2 m (6m − 4)`.
  - `sixMinusFour_of_superadd`: `Superadd → SortFamBound 2 4 24 → SortFamBound 2 5 31 → ∀ m ≥ 12, SortFamBound 2 m (6m − 4)` (via `6m`).
  - `sixMinusFour_of_superadd_window`: `Superadd → SortFamBound 2 a (6a) → window → ∀ m ≥ M0, …`.
- `#print axioms` for all three: `[propext, Classical.choice, Quot.sound]`.
- Build: `lake build SortVsCheck.BlockRoute`, "Build completed successfully (5520 jobs)". Full-build line below.

### (1) Block-tie loss L(a), m = 16, 32, 64, 128 — SAMPLED (`lake exe blockloss K`)

**Method.**
- Circuits are generated in Lean:
  - `stdCirc m`: the stored 7m − 4 design (LSB-first carry, XOR swap, top outputs from a∧¬b). It matches `long_3`/`long_4`.
  - `chainCirc m`: a line-by-line port of `data/astra/masked_chain.py`, 8m − 4.
- Both are checked exhaustively as sorters at m = 4, 5 (`isSorter`) and on every sampled row at large m.
- **Classes are counted on sampled rows, not on all 2^(2m) inputs.** For every first-differing position p ∈ [0, m] (p = m means equal keys), and every prefix fill (random, or the top a levels tied to c, for a ∈ {1,2,4,8,16} and c ∈ {0,1}), K rows are drawn:
  - equal random prefix above p;
  - opposite bits at p;
  - independent random bits below p.
- The tied family is evaluated on the sampled rows inside the tie cube.

**Direction of the error.**
- The full count on the sample equals the gate count for every circuit (all gates are distinct on the sample), so it is exact.
- The tied count on a subset of rows can only be lower than the true count.
- So **sampled loss ≥ true loss**: an upper bound, not a lower bound.

**Validation.**
- At m = 4, 5 the same code on all rows reproduces `CircTest.exactLoss` at a = 1.
- The sampled rows give the same numbers as all rows, for a = 1, 2, 4.

**Results.**
- K = 10 (1870 / 3630 / 7150 / 14190 rows at m = 16 / 32 / 64 / 128), `data/longkeys/blockloss_k10.out`.
- K = 3 in `blockloss_k3.out` shows a few +1 sampling merges.
- Same at c = 0 and c = 1, except one cell (std, m = 128, a = 16, c = 1: 113, a sampling merge).

| design | gates | a=1 | a=2 | a=4 | a=8 | a=16 | per tied bit |
|---|---|---|---|---|---|---|---|
| std 7m−4 | 7m−4 | 7 | 14 | 28 | 56 | 112 | 7 exactly |
| Astra chain 8m−4 | 8m−4 | 6 | 17 | 33 | 65 | 129 | 8 + 1/a (a ≥ 2) |

These values are identical at every m from 16 to 128 (a < m).

- **Is the loss at least 6 per tied bit once a ≥ 2?** Yes on both designs; at least 7 on both.
- **Smallest per-bit loss:** a = 1 on the chain (6), which is Astra's masking at the top pair.
- **BlockSix 2 on these designs:** L(2) = 14 and 17 against the 12 required.
- No design held loses fewer than 6a for any a ≥ 1.

### (2) Which lost classes: top-block sorter vs carry/selector

**Roles.** Each lost class gets the role of its first gate:
- `topout`: a sorter output at a level below a;
- `topblk`: structural support inside the top block, not an output;
- `mixed`: support meets both blocks; this is the carry/selector;
- `lowout`: an output below the block (never lost).

**Lost classes.** "Triv" = becomes constant or a literal; "merge" = merges with another class.

| design | triv topout | triv topblk | triv mixed | merge mixed | total |
|---|---|---|---|---|---|
| std, every a | 2a | 2a (d_l, a_l∧¬b_l) | a − 1 (swap e_l = d_l∧¬s) | 2a + 1 (carry OR/ANDN collapse onto r) | 7a |
| chain, a = 1 | 2 | 0 | 2 | 2 | 6 |
| chain, a ≥ 2 | 2a | 2a − 1 | 2a − 1 | 2a + 3 | 8a + 1 |

- The block-supported lost classes are 4a (std) or 4a − 1 (chain). For a ≥ 2 that is less than s(a), conjecturally 7a − 4.
- So **(B2) fails in the structural sense.** The lost classes do not include a whole width-a sorter whose gates read only the top block.
- About 3a to 4a of the lost classes are carry/selector gates that also read lower bits.
- So (B2) has to be argued in the restriction sense: fix the bottom block, and the carry gates restrict to top-block functions. Gates that read only the top block are not enough.
- The bottom outputs and the lower carry are never lost (lowout = 0, and the mixed losses sit at the block levels).

Full build after this section: `lake build` → "Build completed successfully (5931 jobs)"; after round 2: "Build completed successfully (5935 jobs)". The only `sorry` is the pre-existing one in `TheLemma.lean`.

## Block route, round 2 (2026-12-21)

### (1) Lean: BlockSix 2 + BlockSix 3 from the proved width-2 base (`SortVsCheck/BlockRoute.lean`)

- `sixMinusFour_of_blockSix23 : BlockSix 2 → BlockSix 3 → ∀ m ≥ 4, SortFamBound 2 m (6m − 4)`.
  - The base is `sortFamBound_two_4w` at width 2 (8 = 6·2 − 4).
  - m = 4 comes from width 2 via BlockSix 2, and m = 5 from width 2 via BlockSix 3.
  - Each m ≥ 6 comes from m − 2 via BlockSix 2.
  - So BlockSix 3 is used only at residual width 2, and BlockSix 2 only at residual widths 2 and ≥ 4.
- `strictSeparation_three_of_blockSix23 : BlockSix 2 → BlockSix 3 → ∀ W ≥ 1, StrictSeparation 3 W`.
  - W ≤ 4 uses `strictSeparation_three_le_four`; W ≥ 5 uses `strictSeparation_three_of_sixMinusFour`.
- `#print axioms` for both: `[propext, Classical.choice, Quot.sound]`.

**Which tie values `BlockSix` asks for.** None. It is the weakest form that makes the assembly go through:
- it says only that some width-m sorter family has at least 6a fewer classes;
- it applies only to families with `N S + 5 ≤ 6(m+a)`, i.e. counterexample-size families.

So a block-tie witness may choose the block position and the tie vector c ∈ {0,1}^a freely ("some combination", not "all"). This matters, because "all positions and all vectors" fails on held circuits; see (3).

Caveat: BlockSix a is vacuously implied by `one_lemma` (no family of that size exists). It is a sufficient piece, not an independent fact.

### (2) Are 24 and 31 certified? No

See "(0)" in the previous section; nothing has changed:
- proved: s(2) ≥ 8, s(3) ≥ 12, s(4) ≥ 16, s(5) ≥ 20;
- uncertified solver result: s(2) = 9;
- open: s(3) ≥ 14;
- no solver run exists at width 4 or 5.

The BlockSix 2/3 route needs no base beyond the proved width-2 value.

### (3) Block-tie loss on every held design, any block position: EXACT (`lake exe blocklossall`)

**Method.**
- All 2^(2w) rows (w ≤ 8), so these are exact counts, not samples.
- Blocks of a ∈ {2, 3} consecutive pairs at every start j, with every tie vector c ∈ {0,1}^a.
- Per circuit three numbers:
  - `best`: the maximum over (j, c), which is what a tie witness for BlockSix can use;
  - `top`: the maximum over c at j = 0;
  - `worst`: the minimum over (j, c).
- Inputs:
  - all of `data/astra/*.json` (care_five, care_six, shared_five, compact_five, four_mask, twenty_six_loss, small_middle, …);
  - every twokey6 pool (1915 circuits of 17 gates, w4_grow, repo2, long_*);
  - the masked single-pair designs m3..m8;
  - the inflation chains;
  - stdCirc and chainCirc for m = 3..8.
- Output in `data/longkeys/blocklossall.out`.

**Results.** Minimum over all circuits:

| | a = 2: best | a = 2: worst | a = 3: best | a = 3: worst |
|---|---|---|---|---|
| any width | **13** (17-gate width-3 sorters; residual width 1) | **11** (chainCirc 4–8, four_mask) | **20** (24-gate width-4 sorters; residual width 1) | **19** |
| width ≥ a + 2 | 14 (std 24 at w=4); masked j=1 designs: 15 | 11 | 21 (stdCirc 5–7) | 19 |

- **Smallest best loss per tied bit:** 6.5 at a = 2 (13) and 6.67 at a = 3 (20). Both are above 6 and need the bound only on circuits of optimal size. At residual width 1 the leftover family keeps 4 classes instead of 2, which is why it drops below 7a.
- **Where the best is attained:** always at the top block (j = 0) on every circuit; `best = top` everywhere. So the narrower form "the top block, some c" would also suffice on all data.
- **Worst case drops below 6a:** 11 < 12 at a = 2, on Astra's chain and four_mask (both 8m − 4 at w = 4..8).
  - A form demanding every position or every tie vector would fail on these circuits.
  - It is not a formal refutation: they are far above the size restriction `N ≤ 6(m+a) − 5`.
- **Astra's small adversarial circuits** (care_six 23, twenty_six_loss and small_middle 20, at w = 3, a = 2) lose 16–19 at the top block, and so do masked m*_j1 at w ≥ 4 (15). None of them gets the best loss below 13.

## DeepSix pieces B, C and the dichotomy on data; split proved (2026-12-21)

### Data: EXACT (`lake exe deepsplit`, all 2^(2w) rows)

**Inputs.** 494 circuits of widths 4–8, `data/longkeys/deepsplit.out`:
- every held file with n = 2w and w ≥ 4: long_*, repo2, w4_grow (331), the masked single-pair designs, four_mask, chain_*, the inflation chains;
- stdCirc and chainCirc for m = 4..8.

**Method.**
- Gates are reduced to classes, in order, as in `der_exact_loss`.
- Deep ties: every level j ≥ 2, including the bottom level, at c ∈ {0,1}. That makes 2398 ties.
- Lost gates (`lostGate`) are typed at level j, in this priority order:
  - out: a level-j output;
  - swap: an output XOR a level-j literal;
  - rd: an operand is a level-j input;
  - pp: pure prefix, depending only on levels < j;
  - oth: anything else.

**Results.**

- **DeepSix:** holds on all 494 circuits.
- **A (five, typed):**
  - all 244 ties with loss exactly 5 lose exactly 2 out + 2 rd + 1 swap;
  - **every one of the 2398 deep ties loses at least 5 typed gates** (out/swap/rd; minimum 5).
- **B, pure-prefix classes present:** at every deep j, every circuit has at least 2 pure-prefix classes that are not outputs; the counts grow with j (e.g. stdCirc 5: 5, 8, 11 at j = 2, 3, 4).
- **(i)/(ii), the sixth lost gate.** In 2102 of the 2154 ties with loss ≥ 6, a pp/oth gate is lost. In the other 52 the sixth is a third reader.
  - **MSB-prefix designs** (Astra's chain, four_mask, msb): the sixth gate depends on levels 0..j and merges with the pure-prefix parity/accumulator class of the level above. Example, chainCirc 5 at j = 2: `c6:L[0,1,2] = c4:pp`.
  - **LSB-carry designs** (std, long_*, lsb): the sixth depends on levels ≥ j. Either it merges with the carry from below (stdCirc 5 at j = 2: `c9, c10 : L[2,3,4] = c7`, which is not pure prefix), or it becomes trivial (at j = 3: `c5, c7 : L[3,4] triv`).
  - **What does not change:** the merge partner never depends on level j, but it is pure prefix only in the MSB-side designs.
- **(iii) "some gate with level j in its support restricts to ± a pure-prefix class present": FAILS as a universal statement.**
  - It holds at only 1061 of 2398 ties.
  - It holds at every deep tie in only 48 circuits.
  - It holds at some deep tie in 431 of 494 circuits.
  - It fails at every deep tie on 63 circuits: stdCirc, masked m*_j1, newupper_6, and part of long_*, w4_grow and the inflation chains. These are the LSB-carry circuits.
  - It is also not sufficient: 233 ties satisfy it yet lose only 5, because the merge is inside the typed five.
- **Corrected carrier, true on all data.** Every circuit has a deep tie where an untyped gate is lost. In all 494 circuits that gate can be chosen to depend on level j and to become trivial or merge with a class that does not depend on level j.
- **Dichotomy form.** On data the injective branch (only the typed five lost) occurs at 244 ties. It never occurs at all deep ties of one circuit.

### Lean: `SortVsCheck/DeepSplit.lean` (root-imported)

**Definition.** `TypedAt j g U V t` holds when gate t is one of:
- ± a level-j output `sort2 (w+2) z (pos i j)`;
- ± (output ⊕ `z (pos i' j)`), a swap;
- a gate with U t or V t equal to ± the literal `z (pos i' j)`, a reader.

**Open Props.**
- **`TypedFive` (OPEN):** for every derivation of a width-(w+2) sorter family (w ≥ 2) and every j ≥ 2, the value-0 tie has a set T ⊆ `Lost g j false` with |T| ≥ 5, all typed.
  - Value 1 is the same statement applied to `S.image dual`, which is again a `SortFam`.
- **`Carrier` (OPEN):** for derivations of S and of `S.image dual`, some j ≥ 2 has a lost gate that is not typed, in one of them.
  - This is the weakest carrier form the proof needs. The data support the stronger form above (it depends on j and merges into a j-free class or becomes trivial).

**Proved.**
- `deepSix_of_typedFive_carrier : TypedFive → Carrier → DeepSix`.
  - Five typed plus one untyped gives 6 lost, by `lost_card`/`der_exact_loss`.
  - For the dual side it uses `N_dual`.
- `strictSeparation_three_of_typedFive_carrier : TypedFive → Carrier → SortFamBound 2 4 20 → ∀ W ≥ 1, StrictSeparation 3 W`.
- `#print axioms` for both: `[propext, Classical.choice, Quot.sound]`.
- Full build: `lake build` → "Build completed successfully (5943 jobs)".

**Remarks.**
- `TypedFive` for exactly-5 ties is A/S4. For larger losses it only asks that the typed five are among the lost gates, which holds at all 2398 ties.
- `Carrier` is where the long-key content sits. On data its witness is the gate folding diff_j into the running comparison. That is the prefix accumulator in MSB designs, and the carry in LSB designs, which collapses onto the carry from below.
- So a proof of Carrier has to cover both directions. A prefix-only statement (B + P) is false on the LSB designs.

## Isolated levels: NoIsolatedDeep on data, finer split for long keys (2026-12-21)

### (1) Data: EXACT (`lake exe isolated`, all 2^(2w) rows)

**Inputs.** 5442 circuits of widths 3–8, `data/longkeys/isolated.out`: every held file with n = 2w (including the w = 3 pools), plus stdCirc and chainCirc for m = 3..8.

**Definitions.**
- Dead: constant on the tie cube.
- Isolated(j, c): no dead *gate* lies in the ancestor cone of an output of another level. Inputs are not gates.

**Results.**

- **NoIsolatedDeep as stated (an interior deep level 2 ≤ j ≤ w−2 that is not isolated) is REFUTED at width 4** by my masked design `data/longkeys/masked/m4_j2.json`.
  - It has 28 gates.
  - Level 2, the only interior deep level at w = 4, is isolated at both c, with loss exactly 5 (typed: 2 out, 2 rd, 1 swap).
  - Its live readers are a2 ⊕ G and b2 ⊕ E, with G = [prefix A > B] and E = [prefix A ≠ B] on levels 0–1.
  - DeepSix still holds there, through the bottom level 3 (loss 7).
  - This is also the circuit for request 3 (a width-4 sorter with level 2 isolated): it exists, and its level-2 loss is 5.
  - The refutation is computational (Lean exe, exact). It is not kernel-checked.
- **Isolated interior deep instances:** 30 in total, all in my masked designs m{4..8}_j{2..m−2}, one level each, at both c.
- **Interior form at width ≥ 5:** holds on all data (0 circuits fail).
- **No circuit has every deep level (bottom included) isolated at both c.** So "some deep level, bottom included, is not isolated" holds on all 5442 circuits.
- **Isolated levels per circuit:** at most 6 (j, c) pairs.
  - Bottom levels are isolated very often: 7838 instances, e.g. the stdCirc bottom at c = 0.
  - Level 0: 246 instances; level 1: 96 instances.
  - **No circuit isolates two levels in 1..w−2** (stacking never occurs).

### (2) Finer split for long keys

Each claim below has its status and data. The Lean file is `SortVsCheck/DeepLeak.lean`, root-imported.

**(L) Leak.**
- `Leaky j` holds when a dead gate g_i (i < k) is an input of a live gate (value 0; value 1 via the dual).
- If level j is not isolated, the first live gate on a dead→output path gives a leak. So leaks are weaker than non-isolation.
- PROVED `untyped_lost_of_leak` (path lemma P3, one edge): the live end of a leak is lost (`lost_of_const_input`) and untyped. It is:
  - not a level-j output, since both level-j outputs equal c on the cube (`sort2_embIns_same`, proved);
  - not a swap;
  - not a reader, since a reader whose other input is dead would be dead; and if both sides coincide the dead gate is a literal, contradicting `Der.nt`.
- PROVED `carrier_of_leakyDeep : LeakyDeep → Carrier`.
- PROVED `deepSix_of_typedFive_leakyDeep : TypedFive → LeakyDeep → DeepSix`.
- **Consequence:** at the m4_j2 level-2 tie the loss is exactly the typed five, so by this lemma that level has no leak at all, not just isolation.

**(L23) Simplest atom true on all data.**
- `Leak23 (OPEN)`: every width ≥ 4 sorter family leaks at level 2 or level 3, in S or its dual.
- At width 4, level 3 is the bottom level, which is where m4_j2 leaks.
- PROVED `leakyDeep_of_leak23` and `deepSix_of_typedFive_leak23 : TypedFive → Leak23 → DeepSix`.
- **Data:** no circuit has both level 2 and level 3 isolated at both values.
  - Interior isolation occurs only in the masked designs, one level each, and m4_j2 does not isolate level 3.
  - So non-isolation, and hence a leak, holds at level 2 or 3 everywhere.
- `#print axioms` for all three theorems: `[propext, Classical.choice, Quot.sound]`.
- Full build: "Build completed successfully (5957 jobs)".

**(M) MaskPrefix: masks carry the whole prefix comparison.** Not formalised.
- Claim: if level j ≥ 2 is isolated at c, the live cone readers of a_j and b_j are XOR-type, and their masks are ±G_j and ±E_j.
- Holds at all 30 deep instances, all from one construction family, so this is weak evidence.
- FALSE at j = 1. Only 14 of the 96 j = 1 instances have masks exactly {G, E}.
  - Others use an input literal (x = a1 ⊕ b0, as in Astra's hiding design: u = b0) or a mask depending on lower levels (care_five: L[0,1,2]).
- So "X, Y must be the prefix comparison" is not a theorem even at j = 1. What the masks must achieve is that, on {prefix equal}, the pair (x, y) still decides a_j vs b_j.

**(S) NoDoubleIsolation.** Not formalised.
- Claim: no sorter isolates two levels in 1..w−2.
- Holds on all 5442 circuits.
- At width ≥ 5 it implies the interior NoIsolatedDeep, because there are at least 2 interior deep levels.

**(C) ChainStops: the mechanism behind S.**
- Observation: at every isolated level j (all masked designs, Astra's care_five, care_six, twenty_six_loss, four_mask, chain_5), **no gate computes the prefix comparison through level j**, ±G_{j+1} or ±E_{j+1}.
  - The MSB prefix chain that supplies the masks stops at the isolated level, and the levels below use an LSB carry instead.
  - Isolating a second level j' > j would need masks G_{j'}, E_{j'}, if (M) holds there. Those are functions of a_j, b_j.
- (C) is a conjecture, not forced by any argument here.
  - E_{j+1} = E_j ∨ (x ⊕ y), with x = a_j ⊕ G_j and y = b_j ⊕ E_j, is leak-free on paper, because x ⊕ y restricts to G_j ⊕ E_j.
  - The obstruction appears to be G_{j+1} = G_j ∨ (¬E_j ∧ a_j ∧ ¬b_j). The new term is identically 0 on the tie cube at c = 0, so a gate computing it is dead and feeds G_{j+1}, which is a leak.
  - Unless G_{j+1} is formed in one gate from two live operands, which no held circuit does.
  - This is the sharpest open question for stacking.

**Cost (the "+1 per bit").**
- My masked construction isolates level j at r = 7m + j − 2, which is +(j+2) over 7m − 4.
- The j levels above lose 8 instead of 7: the 5-gate MSB prefix step, against 4 for an LSB carry, adds one class per level above j, and that class is lost.
- So isolating one deep level costs O(j), not O(m). The 8m − 4 chain isolates only level 1 (and the bottom).
- No data bears on the cost of isolating every interior level, since stacking never occurs.

## Blocks after DeepSix: masks under block ties (2026-12-21)

### Lean

- **`TopBlock2` and `blockSix2_of_topBlock2`** are already on main, from the two-key lead in `TopBlock.lean`.
  - I had briefly overwritten that file when the merge brought it in. It is restored to main's version.
  - My `sort2_embIns_same` in DeepLeak.lean is renamed `sort2_embIns_at` to avoid the clash.
- **New, `SortVsCheck/TopBlock3.lean`:**
  - `blk3`, the block substitution of levels 0–2, and `blk3_fam` (the residual is a width-(w+1) sorter family);
  - **`TopBlock3` (OPEN, no size hypothesis):** some tie vector of the top three levels loses at least 18;
  - PROVED `blockSix3_of_topBlock3 : TopBlock3 → BlockSix 3`;
  - PROVED `strictSeparation_three_of_topBlock23 : TopBlock2 → TopBlock3 → ∀ W ≥ 1, StrictSeparation 3 W`.
- `#print axioms` for both: `[propext, Classical.choice, Quot.sound]`.
- **New, `SortVsCheck/BlockMask.lean`:** `HiddenTopMaskDep` and `HiddenTopMaskColl` (OPEN mechanism statements, below). No implication from them is proved.
- Full build: "Build completed successfully (5967 jobs)".

### Data: EXACT (`lake exe blockmask`, all 2^(2w) rows)

**Inputs.** 5436 circuits of widths 3–8, with both refutations added as `data/longkeys/witness/{deepFive4,careFive22}.json`. Output in `data/longkeys/blockmask.out`.

**Method.**
- Every adjacent block (j, j+1) at all four tie vectors: 46208 block ties.
- A level-L reader restricts under its own tie to ± its mask (the other input). So the reader is always lost and the mask carries the information.
- Tested: for masks of live level-(j+1) readers that survive the single tie,
  - (dep) does the mask depend on level j?
  - (coll) is the mask lost under the block tie?

**Where the masks of level 2 in deepFive4 come from.**
- The level-2 readers are a2 ⊕ node16 and b2 ⊕ node16, where node16 = a0 ∧ ¬b0 depends on **level 0 only; it skips level 1**.
- So under the block tie (1,2) the mask neither depends on level 1 nor collapses (`c9: mask c8 NODEP LIVE`).
  - Block (1,2) still loses 16 (typed 10 + untyped 6), because level 1 alone loses 9.
- The level-3 mask (c6) does not depend on level 2 either.
  - **Block (2,3) loses only 10 or 11** (typed 10, untyped 0 or 1): two hidden adjacent levels whose losses simply add.
  - So masking **can** hide two adjacent non-top levels. A form of BlockSix 2 for every block or for a non-top block is false. Only the top block survives.

**careFive22, block of levels 0 and 1.**
- Each single tie loses 5, so both top levels are hidden.
- The block loses 18: typed 9 + untyped 9.
- Both live level-1 masks (c2, c6) depend on level 0 and are lost under the block tie (`dep lostB`).

**Totals over all data.**

| hypothesis | top block (0,1) | non-top blocks |
|---|---|---|
| masks of a *hidden* level j+1 (single-tie loss exactly 5) depend on level j | 164/164 | fails 58/2524 |
| those masks are lost under the block tie | 164/164 | fails 66/2524 |
| block loss when both levels are hidden (5, 5) | min **18** | min **10** |
| same two hypotheses without "hidden" | fail 1084 and 1352 of 3760 (LSB-carry designs, where the level-1 mask is the lower carry; level 1 then loses 7) | — |
| superadditivity, block ≥ L_j + L_{j+1} | fails, including 242 top blocks at w = 4 | fails |
| best top-block loss | min **13** at every width 3–8 | — |

**The two-key lead's "10 typed + 2 untyped" form** of the top-block split is false on data, with typed counted as distinct block-level outputs, swaps and readers.
- At the best top vector, (typed, untyped) is often (9, 4) (791 circuits), (8, 5) (279), (9, 5), or (8, 6). The untyped count makes up for it.
- The minimum of typed + untyped over all observed pairs is 13. No split into a fixed typed count plus a fixed untyped count holds.

### Mechanism and the simplest true statement

**Why the top block is different.**
- A mask for level j+1 can come from any level above j+1. For j+1 ≥ 2 it can skip level j (deepFive4 takes level 2's mask from level 0), and then a block tie at (j, j+1) leaves it alive.
- For level 1 the only level above is level 0. On data, whenever level 1 is hidden, all its surviving masks depend on level 0 (`HiddenTopMaskDep`), and they all die under the block tie (`HiddenTopMaskColl`). So hiding level 1 costs classes that the block tie collects.
- This is the precise version of "masks for level j+1 depend on level j and collapse". It holds for j = 0 only.

**Simplest true statement implying BlockSix 2.** It is `TopBlock2` itself.
- It holds on all data, with min 13.
- Its pieces fail as fixed splits:
  - typed + untyped with fixed parts fails;
  - superadditivity fails;
  - every-block forms fail (10).
- It is needed only at widths m + 2 with m ∈ {2} ∪ [4, ∞), by `sixMinusFour_of_blockSix23`. `TopBlock3` is needed only from width 5 to 2.

**A route to TopBlock2 through the mechanism.** Split on whether level 1 is hidden at the chosen c1:
- **Not hidden:** level 1 loses ≥ 6 alone. The block then needs ≥ 6 more from level 0 after the level-1 tie.
- **Hidden:** `HiddenTopMaskColl` supplies extra lost masks under the block tie.

The counting that would combine these is not done.

## TopBlock3 split, a general-block frontier lemma, and the reduction to one level (2026-12-21)

### Lean: `SortVsCheck/BlockSplitGen.lean` (root-imported)

Names are chosen not to clash with `TopBlock.lean`. All proofs below have no sorry and no axiom.

**Definitions, for any atom substitution e** (a block tie of any size):
- `EDead e f` (:37): f restricts to a constant.
- `deadTyped e k g U V` (:40): lost gates that are dead or read a dead trivial input. This contains:
  - every block output and every block swap (they are dead);
  - every block reader (it reads a dead literal);
  - every internal dead gate.
- `frontierE e k g U V` (:46): live gates with a dead gate input.

**General lemmas (PROVED; blocks of 2 and 3 share them).**
- `frontierE_lost` (:51), the general frontier lemma: a frontier gate is lost and is not in `deadTyped`.
  - It generalises `blk_frontier_lost_untyped` (TopBlock.lean) from `blk` to any substitution and from `BlkTyped` to `deadTyped`.
- `loss_of_split` (:79): `N (S.image (precomp e)) + |deadTyped| + |frontierE| ≤ N S`.

**Split statements.**
- `blk3_atom` (:96).
- `TopBlock3SplitD` (:101, OPEN): some tie vector of the top 3 levels has |deadTyped| + |frontierE| ≥ 18, in every derivation.
- `TopBlock2SplitD` (:108, OPEN): the same with `blk` and 12.
- PROVED `topBlock3_of_splitD` (:114) and `topBlock2_of_splitD` (:121).

**Fixed splits.**
- `Typed15Front3` (:129): deadTyped ≥ 15 ∧ frontier ≥ 3.
- `Typed10Front2` (:140): deadTyped ≥ 10 ∧ frontier ≥ 2.
- Both are OPEN, and **false on held circuits** (below).
- PROVED that each implies its `SplitD` form: `splitD3_of_typed15Front3` (:135), `splitD2_of_typed10Front2` (:146).

**Reduction (question 4).**
- `embIns_true_negIn` (:152) and `N_tie_true` (:161): the tie at value 1 has the same class count as the value-0 tie of the dual family. This bridges the dual-family convention of `TwoKeyTopSix` and `MinCex` to `embIns true`.
- **`topBlock3_of_topSix : TwoKeyTopSix → TopBlock2 → TopBlock3`** (:174): tie the top level, which loses ≥ 6 by `TwoKeyTopSix` at width ≥ 4, then apply the top block of 2 to the residual.
- **`strictSeparation_three_of_topSix_block22 : TwoKeyTopSix → BlockSix2At2 → ∀ W ≥ 1, StrictSeparation 3 W`** (:216), via `topSix_step` (:193) and `sixMinusFour_of_topSix_block22` (:207).
  - `BlockSix2At2` (DeepSix.lean:81) is the finite width-4 statement, and `base4_of_blockSix2At2` gives s(4) ≥ 20.

**Axioms and build.**
- `#print axioms` for `frontierE_lost`, `loss_of_split`, `topBlock3_of_splitD`, `topBlock2_of_splitD`, `topBlock3_of_topSix` and `strictSeparation_three_of_topSix_block22`: `[propext, Classical.choice, Quot.sound]`.
- Build: `lake build` → "Build completed successfully (5969 jobs)".

### Data: EXACT (`lake exe topsplit [-dead] FILE…`, all 2^(2w) rows)

**Inputs.** 5436 circuits with w ≥ 3; 489 of them have w ≥ 4.

**Method.** For each circuit, take the best top tie vector (the one maximising typed + frontier). Two versions of the typed column:
- without `-dead`: lost and `BlkTyped` (block output, swap or reader);
- with `-dead`: lost and (typed or dead), a subset of `deadTyped`, so its counts are lower bounds.

Outputs: `data/longkeys/topsplit.out`, `topsplit_dead.out`, `topsplit_dead_w4.out`.

| a | widths | typed only (two-key lead's `TopBlockSplit`): min typed + frontier | with dead gates (`SplitD`): min sum | target |
|---|---|---|---|---|
| 2 | w = 3 | 10 (w3_17#73) | 11 | 12 (BlockSix 2 is not needed at w = 3) |
| 2 | w = 4, 5, 6 | **11** (newupper_4/5/6, 40 w4_grow circuits) | **13** | 12 |
| 2 | w = 7, 8 | 12 | 13 | 12 |
| 3 | w = 4 | 16 (long_4#3) | **20** | 18 |
| 3 | w = 5..8 | **17** (newupper_5, long_5#2, …) | **20** | 18 |

- **`TopBlockSplit` (TopBlock.lean, typed + frontier ≥ 12) is FALSE on held circuits** at w = 4, 5, 6, which are needed widths.
  - Example: newupper_4 at the best vector loses 13 = 9 typed + 2 frontier + 2 others.
  - The 2 others are **internal dead gates**: e.g. g16 = ¬g15 ∧ d1, with d1 dead. They are lost as trivial, but they are neither typed nor frontier.
  - With dead gates counted, the split holds everywhere it is needed: min 13 for a = 2 at w ≥ 4, and min 20 for a = 3 at w ≥ 4.
- **No fixed split holds.** At the best vector, (deadTyped, frontier) trades off:
  - a = 2, w ≥ 4: (9,4) ×139, (10,3), (11,2), …, so 10 + 2 fails. The minima are 9 and 2, attained by long_4#0 and long_4#1.
  - a = 3: (14,6) ×79, (15,5), (16,4), (17,3), (20,2), so 15 + 3 fails, and 14 + 4 fails too: (17,3), (20,2). The minima are 14 and 2, attained by long_4#0 and long_4#3.
  - Only the sum is robust, so the atoms are `TopBlock2SplitD` and `TopBlock3SplitD`.
- **Single top tie:** the best top single-tie loss is ≥ 6 at every width 4..8 (`lake exe interiorloss -all`). So `TwoKeyTopSix` holds on all held circuits of width ≥ 4.

### Which piece is hardest; does block 3 reduce to block 2 + one level?

**Yes, it reduces.** It is PROVED that `TwoKeyTopSix → TopBlock2 → TopBlock3`. Stronger still, `TwoKeyTopSix + BlockSix2At2` gives three keys outright, with no block statement at widths ≥ 5.

So the whole programme reduces to:
- **`TwoKeyTopSix`:** the top tie loses ≥ 6 at width ≥ 4, unrestricted size. This is the old single-level atom, with no known refutation, and ≥ 6 on all data.
- **`BlockSix2At2`:** finite, width 4, families with N ≤ 19.

The hardest piece is `TwoKeyTopSix`:
- The block statements are no easier: each `SplitD` atom still needs the same trade-off between dead-typed and frontier counts.
- The refutations so far (deepFive4, careFive22, Astra's) all hide non-top levels or live at width 3. None hides the top level at width ≥ 4.
- At the top, the only possible masks are constants and literals (there is no level above), which is the same reason the top block resists in the mask data above.

## TopBlock3 as a sequence of ties (2026-12-21, after main's BlockSeq)

Main was merged first; only lakefile.toml and the root import list conflicted, both resolved by keeping both sides. A duplicate `blockmask` exe entry was removed.

### Lean: `SortVsCheck/TopBlock3Seq.lean` (root-imported)

**Composition, both orders (definitional).**
- `blk3_image_top` (:31): blk3 = the top tie at level 0, then `blk` on the residual's top two levels.
- `blk3_image_blk` (:36): blk3 = `blk` on levels 0, 1, then the top tie of the residual.
- Losses therefore add exactly, in either order: loss3 = loss1 + loss2 = loss2 + loss1.

**Unconditional bound.** `blk3_loss_twelve` (:44): every top block-3 tie vector loses at least 12. This is 4 (`top_loss_four_c`) + 8 (`blk_loss_eight` on the residual).

**Exact-case statements (OPEN).**
- `TopSeq3 K` (:52): if the top tie at c0 loses exactly K, some c1, c2 bring the block to 18.
- `BlkSeq3 K` (:58): if `blk` at (c0, c1) loses exactly K, some c2 brings it to 18.

**Reductions (PROVED).**
- `topSeq3_of_topBlock2` (:64): a top tie losing at least 6 is finished by `TopBlock2` on the residual.
- **`topBlock3_of_topSeq3 : TopBlock2 → TopSeq3 4 → TopSeq3 5 → TopBlock3`** (:70).
- **`topBlock3_of_topFive : TopFiveAny → TopBlock2 → TopSeq3 5 → TopBlock3`** (:81).
- **`topBlock3_of_blkSeq3 : TopBlock2 → BlkSeq3 12 → BlkSeq3 13 → TopBlock3`** (:91). Block losses of at least 14 are finished by the unconditional 4 of the residual's top tie.
- From the previous section (BlockSplitGen.lean:174): **`topBlock3_of_topSix : TwoKeyTopSix → TopBlock2 → TopBlock3`**, with no exact cases at all.

So **block 3 needs no new block atom**: `TopBlock2` plus one single-tie statement suffices. That single-tie statement is `TwoKeyTopSix`, or `TopFiveAny + TopSeq3 5`, or the two exact cases `TopSeq3 4, 5`.

**Axioms and build.**
- `#print axioms` for `blk3_loss_twelve`, `topBlock3_of_topSeq3`, `topBlock3_of_topFive` and `topBlock3_of_blkSeq3`: `[propext, Classical.choice, Quot.sound]`.
- Build: `lake build` → "Build completed successfully (5993 jobs)".

### Data: EXACT (`lake exe seq3`, `data/longkeys/seq3.out`)

**Inputs.** 491 circuits of widths 4–8, including deepFive4.

**Method.** Losses are computed as class counts on nested cubes, so the sequence decomposition is exact.

**Results.**
- **Best block-3 loss:** min 20.
- **Top-first at c0 = 0** (the order used in `topBlock3_of_topSeq3`):
  - The top-tie loss K0 is always at least 6. The distribution of K0 is 6 ×96, 7 ×203, 8 ×106, 9 ×30, then 10–18.
  - **So the cases `TopSeq3 4` and `TopSeq3 5` never occur at width ≥ 4.**
  - K0 + (best residual block-2 loss) ≥ 18 in every circuit.
  - The same holds choosing the best c0 with K0 ≥ 5.
- **Block-first, all four (c0, c1) per circuit:**
  - The block-2 loss K is always at least 13. The distribution is 13 ×256, 14 ×760, 15 ×392, 16 ×276, …
  - **So `BlkSeq3 12` never occurs.**
  - K + (best residual top-tie loss) ≥ 18 at every vector, including all 256 vectors with K = 13.
- **Margins:**
  - Top-first route: the binding case is K0 = 6, which needs the residual block of 2 to reach 12 (TopBlock2). It holds with min sum 20.
  - Block-first route: the binding case is K = 13, which needs the residual top tie to lose at least 5. It holds at all 256 vectors.

**Which combination to pursue:** `TwoKeyTopSix + TopBlock2`.
- On data, `TwoKeyTopSix` (≥ 6 at the top, widths ≥ 4) is exactly what makes the exact cases vacuous.
- `TopBlock2` is needed anyway for BlockSix 2.
- The alternative `BlkSeq3 13` is a residual single-tie statement (top tie ≥ 5 after a 13-loss block). It holds on data, but it is a new conditional atom.

### Background runs (update)

- **Two-level two-key gadget g2l at 13 gates, `exact.synth`:** TIMEOUT at 14400 s (`data/longkeys/g2l_13_long.log`). No result: 13 is neither excluded nor found. Sizes 12 and 13 stay open, and the best known is 14.
- **Same gadget, `gsat` encoder:** the process ended without writing anything (`gs_g2l_13_long.log` is empty). No result.
- **Interior-pair SAT runs** (`adv_deg_pair.py 3 17|18 5 7200`, PAIRS=1): still running at about 220 CPU-min each, with empty logs. Nothing to report.

## TopBlock3 trade-off after the TwoKeyTopSix refutation (2026-12-21)

### Hypotheses refuted: old / new / why

- **`TwoKeyTopSix`** is REFUTED at table level by Astra's `astraFourFive_tables` (AstraFourFive.lean): a width-4 sorter with 215 gates loses exactly 5 at all eight single ties. Affected theorems in BlockSplitGen.lean, now marked in their docstrings:
  - `topBlock3_of_topSix`;
  - `topSix_step`;
  - `sixMinusFour_of_topSix_block22`;
  - `strictSeparation_three_of_topSix_block22`.
- **`TopFiveAny`** is REFUTED (`CircTest.not_topFiveAny`, topFour3: width 3, top loss 4 at both values). Affected theorem in TopBlock3Seq.lean: `topBlock3_of_topFive`, now marked.
- **Old:** "pursue `TwoKeyTopSix + TopBlock2`" (previous section).
- **New:** the live route is **`topBlock3_of_topSeq3 : TopBlock2 → TopSeq3 4 → TopSeq3 5 → TopBlock3`** (TopBlock3Seq.lean:70). It was already proved in the previous round, with no sorry and standard axioms.
- **Why:** the single-level ≥ 6 at the top is false, so the exact cases K0 = 4 and K0 = 5 of the top tie must be handled by the trade-off.
- The implications themselves remain correct; nothing was deleted.

### The trade-off, as asked

All of this is already proved in TopBlock3Seq.lean.
- blk3 = the top tie, then `blk` on the residual (`blk3_image_top`, :31). It also equals `blk` on levels 0 and 1, then the top tie of the residual (`blk3_image_blk`, :36). Losses add exactly.
- **Unconditional:** `blk3_loss_twelve` gives at least 12.
- `TopSeq3 K`: if the top tie at c0 loses exactly K, the residual's block of 2 loses at least 18 − K for some vector.
  - For K ≥ 6 this follows from `TopBlock2`, by `topSeq3_of_topBlock2`.
  - The open cases are K = 4 and K = 5.

### Exact margins (`lake exe seq3`; `data/longkeys/seq3.out`, `seq3_new.out`)

| corpus | top-tie loss K0 at c0 = 0 | residual best block-2 B | K0 + B (target 18) |
|---|---|---|---|
| 491 held circuits, w = 4–8 | ≥ 6 everywhere (6 ×96, 7 ×203, …) | ≥ 12 | ≥ 18 everywhere (min best block-3 loss 20) |
| `data/astra/four_five.json` (Astra, 215 gates, w = 4) | **5**: the TopSeq3 5 case occurs | 206 | 211 |
| `data/longkeys/witness/topFour3_pad4.json` (topFour3 padded to w = 4, 38 gates) | 8 | 22 | 30 |

**How the padding was built.**
- The topFour3 gates are kept for levels 0–2.
- A bottom level 3 is added, selected by s = [a-prefix is min] ∧ (prefix unequal ∨ a3 ≤ b3).
- s is built from topFour3's outputs and the inputs.
- It is asserted to be a sorter by the exe.
- Its top tie loses 8, not 4: the padding's comparison gates die under the top tie. So topFour3's top loss of 4 does not carry over to this width-4 padding, and **no width-4 circuit with K0 = 4 is held.**

**Single-tie losses (`interiorloss -all`).**
- four_five: (5,5) at every level.
- topFour3_pad4: (8,8), (11,11), (12,11), (7,7).

**Summary.**
- `TopSeq3 5` occurs on four_five, with a huge margin (206 against 13 needed).
- `TopSeq3 4` has no instance at width ≥ 4.
- Both are open atoms. Block 3 adds no block-level atom beyond `TopBlock2`.

Full build after merging main and marking the refuted hypotheses: `lake build` → "Build completed successfully (5999 jobs)".

## After TopBlock2/TopBlock3 refutations: marks, hidden-level cost, amortised view (2026-12-21)

Main was merged first; only lakefile.toml and the root import list conflicted, and a duplicate import line was removed.

### (1) Marks: old / new / why

Docstrings are updated in each file. Nothing was deleted.

| item (file) | old | new | why |
|---|---|---|---|
| `TopBlock3` (TopBlock3.lean) | open block atom | **REFUTED** (`CircTest.Hid.not_topBlock3`, hid5) | hidden levels masked by bottom inputs |
| `strictSeparation_three_of_topBlock23` (TopBlock3.lean) | route | rests on refuted `TopBlock2` and `TopBlock3` | same |
| `TopBlock3SplitD`, `TopBlock2SplitD` (BlockSplitGen) | open atoms | REFUTED on main (`not_topBlock3SplitD`, `not_topBlock2SplitD`) | they imply the refuted targets |
| `Typed15Front3`, `Typed10Front2` (BlockSplitGen) | open, false on data | **REFUTED in Lean**, `SortVsCheck/BlockRefuteMarks.lean`: `not_typed15Front3`, `not_typed10Front2` | they imply the `SplitD` forms |
| `TopSeq3 4`, `TopSeq3 5` (TopBlock3Seq) | open exact cases | REFUTED on main (`not_topSeq3_4`, `not_topSeq3_5`) | hid5 |
| `topBlock3_of_topSeq3`, `…_of_blkSeq3`, `…_of_topFive`, `…_of_topSix` | live route | correct implications with false hypotheses | as above |
| `HiddenTopMaskDep`, `HiddenTopMaskColl` (BlockMask) | mechanism | not refuted as stated, but no longer a route | in blockTen4 and hid5 the level-1 masks are bottom input *literals* (a3, b3), and level 1 loses 6, so the hypothesis "loses exactly 5 with gate masks" never fires. "Masks of level 1 come from level 0" is false at width ≥ 4 |

**Still valid and reusable:**
- `frontierE_lost`, `loss_of_split`, `N_tie_true` (BlockSplitGen);
- `blk3_image_top`, `blk3_image_blk`, `blk3_loss_twelve` (TopBlock3Seq);
- `BlockSix a` and the size-restricted forms.

`#print axioms` for `not_typed15Front3` and `not_typed10Front2`: `[propext, Classical.choice, Quot.sound]`.

### (2) Hidden-level designs at long keys (`lake exe hidgen`, `data/longkeys/hidgen.out`)

**Generator.** `hidCirc w masks` (LongCircs.lean) generalises hid5 to any width:
- a selector chain from the bottom;
- one 11-gate block per level j ≤ w−3, with readers a_j ⊕ M_j and b_j ⊕ M_j, where M_j is a bottom-level input;
- a mask change M_j ⊕ M_{j+1} and 8 gates updating the masked selector;
- a 4-gate output stage per level ≥ 1;
- top outputs a0 ∧ b0 and a0 ∨ b0.

Its size is **15w − 19**, one gate above hid5 (55 at w = 5). Every instance is asserted to sort exhaustively (w ≤ 8).

**Results, exact for w = 4..8.**

| design | w | N | 6w−4 | excess | best single-tie loss per level | best block-2 per adjacent block | greedy top-chain profile (to width 2) |
|---|---|---|---|---|---|---|---|
| hid, masks (b_L, b_P, a_L) cycled | 4 | 40 | 20 | 20 | 4,6,11,10 | 10,24,29 | 4,6 |
| | 5 | 55 | 26 | 29 | 4,6,6,11,14 | 10,12,24,36 | 4,6,6 |
| | 6 | 69 | 32 | 37 | 5,6,6,6,11,20 | 11,12,12,24,42 | 5,6,7,9 |
| | 8 | 97 | 44 | 53 | 4,6,7,6,6,6,13,22 | 10,13,13,12,12,26,54 | 4,6,8,14,14,9 |
| hid, masks (b_L, a_L) (2-cycle) | 8 | 95 | 44 | 51 | 5,7,7,7,7,6,7,40 | 14,16,16,16,13,20,52 | 5,9,14,14,14,9 |
| std 7w−4 | 8 | 52 | 44 | 8 | 7 ×7, 6 | 14 ×6, 13 | 7 ×6 |
| Astra chain 8w−4 | 8 | 60 | 44 | 16 | 6,5,6,… | 17,11,14,… | 6,11,8,8,8,8 |

Sizes for w = 9..16 (N ≤ size; these classes were not enumerated): hid 15w − 19 (116..221), std 7w − 4 (59..108), chain 8w − 4 (68..124), against 6w − 4 (50..92).

**Cost of hiding.**
- A hidden level costs 11 + 4 = 15 gates in this design, against 7 per level in std: **+8 gates per hidden level**.
- What that buys is small: the level's single-tie loss drops from 7 to about 6, and the top tie drops to 4.
- So N − (6w−4) grows by about 8 per level: hid's excess is about 8w, chain's 2w, std's w.

**Can masks be shared?**
- A 3-cycle of bottom masks (b_L, b_P, a_L, repeating every 3 levels) hides every level 1..w−3: they lose 6.
- A 2-cycle (b_L, a_L) does **not** hide: those levels lose 7.
- So a mask can be reused at distance 3 but not at distance 2. No sharing below one fresh reader pair per level was found.
- Whether 15 per hidden level is optimal was not searched (no care-set shrink run). Only upper bounds.

**The binding design at long keys is std 7w − 4.**
- It has the smallest excess on the data, w (5..8 at w = 5..8), against chain 2w and hid about 8w.
- All refutations of unrestricted tie statements sit at large excess: blockTen4 16, hid5 29, astraFourFive 195, deepFive4 8.
- Across all 5446 held circuits:
  - circuits of width ≥ 4 whose best top tie loses < 6 have **excess ≥ 8 at w = 4, ≥ 29 at w = 5, and none exist at w ≥ 6**;
  - the minimum excess overall is 4, 5, 6, 8, 8 at w = 4..8 (std-like circuits; size is used as an upper bound for N).
- So the data say every held sorter satisfies N ≥ 6w − 4, with a margin of about w at the cheapest design. Cheap designs never hide the top.

### (3) Amortised candidates as Props: `SortVsCheck/Amortised.lean` (root-imported)

- **`TopSixNear E` (OPEN):** at width m ≥ 4, N ≤ 6m − 4 + E implies some top tie loses ≥ 6.
  - The data are consistent with **E ≤ 7**: the smallest excess with a top loss < 6 at w ≥ 4 is 8.
- **`TopSixSmall` (OPEN):** the N ≤ 6m − 5 case. `topSixSmall_of_near` proves it follows from `TopSixNear E` for every E.
- **PROVED:**
  - `sixMinusFour_of_topSixSmall : TopSixSmall → BlockSix2At2 → ∀ m ≥ 4, SortFamBound 2 m (6m − 4)`;
  - `strictSeparation_three_of_topSixSmall` (three keys at every width).
  - These are the single-level analogue of `TopBlock2Small`.
- **`SumSingleSix` (OPEN, no implication):** the best single-tie losses summed over all levels are ≥ 6m − 4.
  - It holds on all 5446 circuits and is tight on astraFourFive (5 at all 4 levels = 20).
  - It bounds N only together with a disjointness statement for lost sets across levels (LostSets.lean `Disj`), so it is not a route by itself.
- **Why only size-restricted (near-optimal) statements survive.**
  - Unrestricted per-tie and per-block statements fail as soon as about 8 extra gates per level are spent hiding levels (masks from bottom inputs never die under top ties).
  - The residual then carries the extra classes: hid w = 8 keeps 42 classes at width 2.
  - The full chain identity N = (top-chain losses) + N(residual) makes any unrestricted amortised chain statement equivalent to the target itself, unless it is size-restricted.

`#print axioms` for `sixMinusFour_of_topSixSmall` and `strictSeparation_three_of_topSixSmall`: `[propext, Classical.choice, Quot.sound]`.

Full build: `lake build` → "Build completed successfully (6013 jobs)".

## Stopped (2026-12-21, managing session: user asked to stop)

Everything above is committed and pushed. Unfinished items:
- `adv_deg_pair.py 3 17|18 5 7200` (PAIRS=1, interior D ≤ 5 at r = 17, 18): still running, with empty logs and no result. They are left running and not recorded as results.
- g2l gadget at 13 gates: `exact.synth` timed out at 14400 s, and `gsat` produced nothing. Open.
- Hidden-level designs: optimality of 15 gates per hidden level was not searched (no care-set shrink). w = 9..16 sizes only; their classes were not enumerated.
- Open atoms: `TopSixNear E`, `TopSixSmall`, `SumSingleSix` (Amortised.lean); `BlockSix2At2` (DeepSix.lean); `BlkSeq3 12/13` (status unknown; only used with the refuted TopBlock2).
