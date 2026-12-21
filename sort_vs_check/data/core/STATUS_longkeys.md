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
