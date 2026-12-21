# Rubric of things to try (2026-12-20)

Source: data/core/WILD_IDEAS.md (ideas agent; all numbers there are uncertified solver runs).
Each row: steps in order, the first test, and the condition that kills it. Status is updated as leads report.

## The single hard thing (same stopping point every time)

Gate elimination credits the gates on ONE fixed outcome (one winner, one tie pattern, one restricted input).
The gates that DECIDE between outcomes, and gates reused across bit levels, get no credit.
Seen at: `TightO2` (three-key sorter, about m gates short), `PureChainFromTwelve` (one comparison, 11 vs 12 gates on 7 inputs),
`CmpU2Step` (no-XOR comparison, 3 vs 4 per level), M4 on the ladder (bits routed separately), tag reduction (checker bound too weak).
Numerically: we prove 1.5 to 2.33 gates per input bit; three keys need 2.67.

## Live ideas

| # | Idea | Steps | First test (under an hour) | Kill condition | Owner | Status |
|---|---|---|---|---|---|---|
| R1 | Peel the BOTTOM bit level with free substitution. No upper output depends on the three lowest bits, so they may be replaced by constants or by any existing wire, and what remains is a sorter one bit shorter | 1. Lean: substitution of bottom bits by wires keeps a (w-1)-sorter. 2. Finite fact: the bottom level with all prefix functions free costs >= 8 (three keys, ties allowed). 3. Step lemma: some substitution removes >= 8 classes. 4. Induction gives 8w-c | Exact cost of the three-key bottom level with free prefix functions: 7 SAT or UNSAT | 7 is SAT, or a family whose bottom-dependent gates survive every substitution | three-key lead | steps 1-2 done (Lean substitution lemma; bottom level >= 8 by solver). Stopped at `BottomAbsorb`: bottom-dependent gates reused by the upper part. Now testing on two keys (`BottomKill 2 w 5`) |
| R3 | Two-ended step: if the top peel is tight, the bottom peel must be loose | 1. Compute the bottom kill on every stored top-tight family. 2. If always >= 8, state "tight at top implies >= 8 at bottom". 3. Prove with R1's substitution lemma | Bottom kill on Four8 optima and the AND/XOR-tight shapes | One family tight at both ends | three-key lead | assigned with R1 |
| R2 | One live key against a free pair: gates depending on key c, with every function of (a,b) free, lower-bound the sorter | 1. Lean: SORT(3,w) >= G_key(w). 2. Exact G_key(2), G_key(3). 3. Slope of G_key | G_key(2): 9, 10, 11 | G_key slope below 8 | machine lead | G_key(2) >= 10; needs 12 to beat the checker alone; not shown to reach slope 8 |
| R4 | Restricted model: every top-down serial sorter needs >= 8w-2 | Rests on R1's finite fact; then a Lean theorem in Restricted/ | same as R1 | same as R1 | after R1 | queued |
| R5 | Checker top gadget in 7 gates | - | - | - | ladder lead | KILLED: sizes up to 8 UNSAT, exact cost 9; no 8w-7 checker this way |
| R6 | One comparison: rule out 11 gates for the three-level chain (`PureChainFromTwelve`) | 1. Extend the wiring argument from 7 to 11 gates, or cube-split solver run. 2. Lean | 11-gate run on 7 inputs | none; it is a finite fact | placement lead | running |
| R8 | Ladder hybrid: are the stored optimal small sorters in bit-routing form (every output bit a selected copy of an input bit)? If yes, state that as a named Prop and count selectors exactly for three keys | 1. Check stored optimal sorters at (3,3), (3,4), (4,2). 2. If all are in that form, name the Prop and prove the restricted theorem. 3. Ask what forces the form in general | The form check on stored circuits | Any optimal sorter that mixes bits | ladder lead | queued (from data/core/OAI_SMALL.md; agent odds 30-40% for a restricted theorem, 3% for general circuits) | **KILLED 2026-12-20**: the optimal (2,2) sorter XOR-mixes bits (STATUS_ladder.md). By-product proved: `m3_sep_27`, restricted-model crossing at (27,5). |
| R9 | OpenAI shell only: sorter >= distinctness - overhead, with a direct distinctness bound | needs distinctness > 5.4 to 7 gates per input bit at (16,8) | elimination on distinctness (6,3) | no step above 3 per bit | none | parked (1-2%) |
| R10 | Top-tie lemma for one comparison: in any family containing LE_w over its own 2w inputs (no extra inputs), tying the top bit pair removes at least 4 classes. The residual is exactly LE_(w-1), so the induction closes and gives 4w-3 | 1. Solver: is there a 10- or 11-gate LE_3 family where every tie removes at most 3? 2. Case split on the first gates reading the top pair. 3. Lean | adversarial run at w = 3, sizes 10 and 11 | a SAT answer (a circuit where every tie kills at most 3) | placement lead | assigned (from data/core/CRAZY_TESTS.md idea 8: no such LE_2 circuit at any size; 6606 sampled LE_3 families all lose >= 4) |
| R7 | Routing direct sum by linearising gates in the data bits; LP-found potential function; tightness for all three choices of last key at once | see WILD_IDEAS.md | see file | see file | none | parked (2-3% each) |

## Killed (do not retry without a new angle)

| Idea | Why it fails |
|---|---|
| Cheaper serial checker with slope below 7 | every one-level gadget costs >= 7 with free state encodings (solver) |
| Reduce from the adder (5n-3) | sorter state changes at most once per pair; a carry can change at every level |
| Compose cheap 3-sorters to contradict an n-key bound | composed cost stays above every proved n-key bound |
| Count classes on promise domains (sorted inputs) | on the sorted domain the residual costs 0 |
| Subsets of levels / limit slope | subadditivity gives a limit but no value |
| Information / communication / Kolmogorov between levels | holding state is free; 13 states vs 5 is at most 2 wires |
| Fold outputs into one output | needs a 2.33-per-input single-output bound on a non-disperser |
| GF(2) rank / degree per level | optimal LE_3 circuits exist with 3 AND-type and 6 XOR gates; rank is 1-2 per level (CRAZY_TESTS 3) |
| Symmetry orbit counting | only the outputs are forced (CRAZY_TESTS 4) |
| Top and bottom restriction combined, sensitivity mass, averaging over a level | all fall short on optimal LE_3 families (CRAZY_TESTS 5-7) |
| `PairKillOpen` as first stated | padded family loses only 2 (confirmed twice); replaced by `PairKillMinOpen`, which restates the target |
| Winner-slice counting for `TightO2` | caps at about 6m+1; needs about 7m+1 |

## Stopping-point log (most recent first)

| Date | Route | Where it stopped | Same obstacle? |
|---|---|---|---|
| 12-20 | Bottom peel, two-key per-level inequalities | per-level private count is not a finite fact once shared controls are free; one whole-key comparison is counted at every level and serves all short levels | yes: shared control chain |
| 12-20 | Bottom peel, level-separable theorem | proved 8w-2 for circuits with no cancellation gates (given `BottomLevelEight`), but every known sorter at width >= 3 has them | yes: cancellation gates = upper selectors steered by a whole-key comparison |
| 12-20 | Bottom peel, `BottomAbsorb` / `CancelStepOpen` | bottom-dependent gates reused by the upper part survive substitution as new classes | yes |
| 12-20 | Top-tie lemma `TopTieOpen` (one comparison) | not refuted, padding-proof, exhaustive at width 2; proof needs 4 kills per tie, tools give 2 | yes, smallest instance |
| 12-20 | `TightO2` (three keys, top side) | winner-slice counting caps near 6m+1, needs about 7m+1 | yes: gates deciding between outcomes |
| 12-20 | Cheaper checker | top gadget exactly 9; serial gadget >= 7 | closed (not an obstacle; the checker side is tight enough) |
| 12-20 | OpenAI proof at small sizes | contradiction step has no finite form | different: asymptotic method |

Common statement: a control computed once from all bit levels (a whole-key comparison chain, about 3-4 gates per level) is reused by every level's selectors. Per-level arguments see it as free; whole-circuit arguments count it once. Any proof must charge each level for its share of that chain.

- 2026-12-20, weighted count for the three-key top step (machine lead, `data/core/STATUS_weighted.md`): INCONCLUSIVE. Stops at a *different* point: no three-key circuit near the lower bound exists in our data at w >= 2 (SORT(3,2) known only in [14, 27]), so every family has 7+ classes of slack per top step and no test can tell a good measure from a bad one. Second recurring stopping point: **no tight three-key data**.

- 2026-12-20, level counting applied to one comparison (three-key lead, `data/core/STATUS_bottom.md` section "LE level count"): KILLED. On optimal LE_3 circuits 5 to 7 of the 9 gates span several bit levels, so a per-level count misses them. Same stopping point as the sorter: the running comparison is one object crossing every level. Top-tie counterexample search at w=3, 9 gates: 6478 cubes closed, none satisfiable, 67 open (unknown).
- 2026-12-20: SORT(3,2) <= 25 (was 27), circuit `data/machine/circuits/sort_3_2_25.json`, re-checked on all 64 inputs by the managing session.
- 2026-12-20, chain form (three-key lead, `data/core/STATUS_bottom.md`): four fixed ways of assigning gate classes to bit levels (lowest level, highest level, cumulative either way) all FAIL on optimal comparison circuits. The only form that survives is "tying the top pair removes 4 classes", which is `TopTieOpen` itself. So `TopTieOpen` cannot be weakened to a counting rule; it is the atom.
- 2026-12-20, user direction: two-bit (short-key) sorter data is not the target. Only long keys count (three keys, w large; threshold "for all w >= w0" is fine). Short-key searches stopped; idle leads moved to (a) the threshold form of the top-side crux using Astra's m >= 4 lemmas, (b) per-level measurements on long-key sorter circuits (w = 8..64).
- 2026-12-20, threshold form (machine lead, `SortVsCheck/O2Threshold.lean`, `data/core/STATUS_threshold.md`): PROVED conditional `TightO2From 3 → StrictSeparation 3 W` for all W ≥ 1. Remaining open part of the crux, for long keys: (1) at B = 6m, exclude an exact two-key chain node and the WinnerReader exception; (2) the whole range 6m < B ≤ 8m − 4, untouched.
- 2026-12-20, **new single target** (machine lead, `SortVsCheck/O2At.lean:150`, proved, standard axioms): `strictSeparation_three_of_twoKey_six : (∀ m ≥ 4, SortFamBound 2 m (6m − 2)) → ∀ W ≥ 1, StrictSeparation 3 W`. Three-key separation at every width follows from a TWO-key sorter lower bound of slope 6 for long keys. Proved today: 4m. Best known two-key circuits: 9, 17, 24, 52, 108, 220 at m = 2, 3, 4, 8, 16, 32 (slope about 7), so the premise is consistent with all known circuits. Also proved: residual bound 7m+1 (`twoTopZeroW_seven_add_one`). Bottom peel for two keys caps at 5 per level (gadget is exactly 5), so slope 6 must come from the top side or a whole-circuit count.
- 2026-12-20, two-key slope 6 from the top (machine lead, `data/core/STATUS_twokey6.md`): INCONCLUSIVE. The step is "tying the top pair of a two-key sorter removes >= 6 classes" (width >= 3; at width 2 only 5 is possible). Solver: holds on all 1774 optimal SORT(2,3) families sampled (6 in 1525, 7 in 249); adversarial search at 17-19 gates gave no answer. Proved so far: 4. Constant: slope 6 with proved seeds gives 6m − 4 or 6m − 3, one or two short of 6m − 2; needs a seed N(3) >= 16 (or N(4) >= 22). The (first-zero, second-zero) losses vary (5,1), (4,2), (3,3), ... so the proof must count both tops together.
- 2026-12-20, formal target (machine lead, `SortVsCheck/TwoKeyTopSix.lean`, proved): `TwoKeyTopSix → TwoKeySeed16 → ∀ W ≥ 1, StrictSeparation 3 W` (`strictSeparation_three_of_twoKeyTopSix`). Both hypotheses open. Decomposition route (two-key lead, `SortVsCheck/TwoKeySix.lean`): restricting the low pair to (0,1) turns a sorter family into a sorter + comparison family, kill only 2; conditional `CombTopTie6 → SortFamBound 2 m (6m − 7)`, 5 short; no unconditional gain over 4m. The reduction has no slack: exactly 6m − 2 is needed.
- 2026-12-20, long-key data (ladder lead, `data/core/STATUS_longkeys.md`): three-key sorters at w = 8..64 cost exactly 21 per middle level by every measure (gates, classes killed by tying a level from top or bottom); the checker exactly 8. Single compare-exchange level gadget is exactly 7 (6 UNSAT). No circuit with slope below 21 found (resynthesis 60 min each); new best 323 at (3,16), top-level saving only. Almost every gate spans several levels. Proved per-level kill is still 7; the data give no reason why 9.

## The one lemma (2026-12-20, user direction)

Pattern in everything that failed: each route proves "about 4 gates per bit level" for a job whose real cost is 6 to 8 per level, and the missing gates are always the ones that carry the comparison across levels and steer the swap. One statement now carries all of it for three keys:

`SortVsCheck/TheLemma.lean:19` — `theorem twoKey_six (m) (hm : 4 ≤ m) : SortFamBound 2 m (6*m − 2) := by sorry` (OPEN, the single assumed lemma).
From it, with no other hypothesis: `strictSeparation_three_all : 1 ≤ W → StrictSeparation 3 W` (axioms: standard + sorryAx).

Pieces of the lemma: (P1) `TwoKeyTopSix` step, 4 proved, 6 needed; (P2) seed `TwoKeySeed16`. Not yet shown to follow from it: one-comparison 4w − 3, general n, growth with n.

### Pieces of the one lemma (2026-12-20)

`twoKey_six` is now proved from two smaller open theorems in `SortVsCheck/TheLemma.lean` (`piece_step` :26, `piece_seed` :30).

| piece | statement | proved so far | attack | owner |
|---|---|---|---|---|
| S (step) | tying the top pair of a two-key sorter (width ≥ 4) removes ≥ 6 classes | 4: the two top outputs (AND, OR) and the first reader of each tied bit | S1: a fifth class (the gate that tells "tops differ" from "tops equal"); S2: a sixth (the swap control for the lower levels); count both tops together | machine lead |
| S-test | is S false? | holds on 1774 optimal 3-bit families | cubed solver search for a circuit with kill ≤ 5 at 17–19 gates; cheaper long-key two-key circuits | three-key lead; ladder lead |
| D (seed) | no two-key 3-bit sorter with ≤ 15 classes | 12 | solver UNSAT at 15, then a Lean certificate | three-key lead |
| C (slack) | one more class in the three-key residual lemma (`twoTopZeroW_twoKey_add`: L + 2m → L + 2m + 1) | — | would lower the need to 6m − 3 and make D unnecessary (N(2) ≥ 9 plus S from width 3) | two-key lead (after its current task) |

**Update, same day (two-key lead, `SortVsCheck/FromTheLemma.lean`, `data/core/STATUS_onelemma.md`).** The lemma can be lowered by 2: `∀ m ≥ 4, SortFamBound 2 m (6m − 4)` already separates three keys (one key step adds 2w: 8w − 4 > 8w − 5; `strictSeparation_three_of_sixMinusFour`, standard axioms). So the seed drops from 16 to **14**: `TheLemma.lean` now has `piece_seed14 : SortFamBound 2 3 14` and `strictSeparation_three_all` rests on `piece_step` + `piece_seed14` only. Proved towards the seed: N(2) ≥ 8 and 4 per step, i.e. 12. The seed follows from the step taken once more at width 3 → 2 (kill ≥ 6, seen on all 1774 optimal families), or from a finite fact (no 13-class two-key 3-bit family).
From `twoKey_six` alone: nothing for one comparison (gives only 2m + 2), and for n ≥ 4 keys nothing (key step adds 2w per key, checker needs 4w − 2). Proposed companion `KeyStepFour` (adding a key costs ≥ 4w − 2): with it, separation for all n ≥ 3, w ≥ 3 is proved (`strictSeparation_open_of_keyStepFour`). Constant-ratio and n log n statements are not derivable from any linear lemma.

**Update 2 (two-key lead, `SortVsCheck/SeedFree.lean`, proved, standard axioms).** No seed is needed: `strictSeparation_three_of_from1 : TwoKeyTopSixFrom1 → ∀ W ≥ 1, StrictSeparation 3 W`, where `TwoKeyTopSixFrom1` is the top-six step for every two-key width ≥ 3 (so it also runs from width 3 to width 2), starting from the proved `SortFamBound 2 2 8`. The single lemma is therefore: **tying the top bit pair of any two-key sorter of width ≥ 3 removes at least 6 gate classes** (4 proved). Evidence: all 1774 optimal 3-bit families; non-optimal circuits untested (solver search running). Lean clean-up to exactly one sorry (`one_lemma`) is with the two-key lead.
Pieces now: S1 fifth class, S2 sixth class (machine lead); width 3 → 2 case by hand (two-key lead); counterexample search (three-key lead); cheaper long-key two-key circuits (ladder lead).

**Update 3 (machine lead, `SortVsCheck/TwoKeyTopPieces.lean`, `data/core/STATUS_twokey6.md`).** Step split in Lean. K = the first non-symmetric gate plus every class that is a function of the two top bits alone (|K| ≥ 3 proved). Proved: the tie kills ≥ |K| + 1, and ≥ |K| + 2 when the family is unmasked at the other top bit. So six is proved for |K| ≥ 5 and for |K| = 4 unmasked; five for |K| ≥ 4 and |K| = 3 unmasked. Open residual (`TwoKeySixResidualOpen`): |K| = 3, or |K| = 4 masked. Data: optimal circuits always have |K| = 3 or 4, so the proved cases never occur there; in 74% of optimal families at least 3 of the kills are MERGES of two distinct classes that do not read the top bits alone. **First case that resists: nothing in the current calculus forces two distinct non-top classes to merge under the tie.** This is the same thing as before in its smallest form: the gates that carry the comparison to the lower levels.

**The atom (2026-12-20, user direction: isolate the single hardest part).** Lean now has exactly one new sorry: `one_lemma : TwoKeyTopSixFrom1` (`SortVsCheck/TheLemma.lean:26`); `strictSeparation_three_all` rests on it alone. Inside it, the proved part is everything except `TwoKeySixResidualOpen` (thin top: |K| = 3, or |K| = 4 masked), and inside that the resisting core is the **forced merge**: under the top tie, two distinct gates that are not functions of the top bits alone must become equal.
Tie-back to known hard things: the lemma asks for 6m − 4 gates on 2m input bits, i.e. **3 gates per input bit** for the two-key sorter. The best explicit lower bounds known for any function over the full binary basis are 3n − o(n) (Blum 1984) and about 3.01n to 3.1n (Find–Golovnev–Hirsch–Kulikov 2016; Li–Yang 2022), all by gate elimination with exactly this kind of merge / case analysis. So the atom sits at the known frontier of the gate-elimination method, not beyond it: the same technique that gives Blum's 3n should be the right tool, and nothing stronger than that is being asked.

**Update 4 (machine lead, `data/core/STATUS_twokey6.md`, "Forced merges").** On all 1662 optimal families where the tie removes exactly 6: every removed gate is either dead (constant or a copy of an input bit after the tie) or **absorbing** (after the tie it equals one of its own two inputs). So the atom in its simplest form: *after tying the top pair, at least 6 gates become degenerate* (constant, or equal to one of their inputs up to negation). This is literally the counting unit of classical gate elimination (Blum, Demenkov–Kulikov). The split between "dead" and "absorbing" is not stable (2+0+4, 2+3+1, 4+0+2, ...); only the sum is. The suggested sub-claim "≥ 2 absorbing gates when |K| = 3" is false on data (29 families have 1).

**Update 5 (machine lead `SortVsCheck/TwoKeyDegenerate.lean`; two-key lead `SortVsCheck/PairTie.lean`, `data/core/STATUS_atom.md`).**
- Atom, current smallest form: under the tie, gates that read a tied bit directly are degenerate (proved; r = 3, 4 or 5 of them on data); the rest of the six must be a **cascade of 6 − r further degenerate gates that do not read a tied bit**. Degenerate count is exactly 6 in all 1915 optimal families. Hardest pattern: r = 3 (615 families), needing a cascade of 3.
- Why the Demenkov–Kulikov 3n argument does not close it: there a gate fed by both substituted variables becomes CONSTANT, so its successors die for free. In the sorter the gates fed by both top bits that every circuit must have are the outputs AND/OR, which become a LITERAL under the tie, so their successors need not die. The substitution that would make them constant (b_top := not a_top) destroys the sorter, so it cannot drive the induction.
- Weaker lemma: tie ANY bit pair, chosen per circuit (`TwoKeyPairSixFrom1`; three-key separation proved from it). Gate elimination's freedom to choose the variable from the circuit is now available.

**Update 6.** `one_lemma` is now the any-pair statement `TwoKeyPairSixFrom1` (`TheLemma.lean:26`, the only new sorry; `strictSeparation_three_all` checked: standard axioms + sorryAx). Pair-choice analysis (two-key lead, `STATUS_atom.md`, by hand): choosing the pair of the topologically first gate gives about 4 guaranteed kills when that gate reads one pair (A1) or is AND-type across two pairs (A2). **First failing step: the first gate is an XOR of bits from two DIFFERENT pairs (A3).** Fixing one bit turns it into a copy of the other, so its successors need not die; the Demenkov–Kulikov fix (substitute y := x ⊕ c) would tie bits of different pairs, which does not leave a sorter. Same obstruction as in the three-key crux (XOR masks across levels). Remaining two kills in A1/A2 are again the comparison-select merge.

**Feebly one-way literature (agent, `data/core/FEEBLY.md`).** Their lower-bound tools (Lamagna–Savage output counting; "two gates per variable unless it is an output"; block additivity) are 2-per-input methods; applied to the two-key sorter they give 2m, with ceilings 4m to 4m + 1, already proved. They contain no step where a constant gate kills its successors. Sort vs check is not the compute-vs-invert shape (their gaps come from many outputs each depending on all inputs; the sorter's dependency pattern is triangular). "Does something already do what we want": no; largest proved general-model gap is a factor 2 (Hiltgen), trapdoor 25/22 to 7/5; bigger gaps only in the random-oracle model, against constant-depth adversaries, or under conjectures. Sources read vs abstract-only are listed in the file. One bookkeeping idea: wire count shows 6m − 4 is the same as "average fan-out 4 per input bit"; inputs supply 2, the missing part is fan-out excess of internal control wires.

**Update 7 (machine lead, "Every level").** Width 3, 1915 optimal families, degenerate gates under the best tie: top 6 always, **middle 7 always**, bottom 5 or 6. The cascade is almost entirely successors of readers that became CONSTANT (AND-type readers); XOR-type readers only become copies and add nothing beyond themselves. `degen_of_const_parent`, `degen_of_pair_reader` proved. A general "cancelling an irrelevant variable costs k gates" lemma is FALSE (p = v⊕a, q = v⊕b, s = p⊕q). Choice rule "pair of the first gate" fails (5 in 29 families). Next atom to isolate: a statement about the TYPES of the gates reading the tied pair (AND-type vs XOR-type).

**Update 8 (two-key lead, `data/core/STATUS_atom.md` "The XOR-reader case", by hand).** The atom, isolated one step further. Two cases for the tied pair j:
- AND case (some reader is AND-type): choosing c at its controlling value makes it constant and its successor degenerate: about 5 guaranteed, the 6th open.
- XOR case (every reader of a_j, b_j is XOR-type, none reads both): proved by hand kill ≥ |R| + 2 with |R| ≥ 2, i.e. only 4, and the readers alone cannot give more: the "masked pair" k = b_j ⊕ m, g = a_j ⊕ k carries all the pair's information through two gates. Kills 5 and 6 must come from cancelling the mask m before the other outputs.
**Atom: "mask cancellation costs two"** — in a sorter where a pair enters only through masked XOR readers, at least two further classes merge under the tie. Same XOR-masking obstruction as the three-key crux (O2), now localised to one bit pair of a two-key sorter. Data: even so, the middle tie gives 7 in all optimal 3-bit families.
Also merged: `Seed14` conditional pieces (13/14 at width 3) from the two-key lead.

**Update 9 (machine lead, `SortVsCheck/TwoKeyReaderCount.lean`, "Reader types").** Independent confirmation of the atom from data. Three local moves are proved (a gate reading a tied bit; a gate reading a constant gate; a gate whose two inputs become equal), and `TwoKeyPairTieCount` (some pair has six such gates) implies three-key separation. On data: middle tie = readers + successors of constant gates = 7 in all 1915; top = 6 in 1781, and 5 + one "inputs merged" gate in 134. The only way below the simple count is the **doubly XOR-masked pair**: g6 = a ⊕ h, g7 = b ⊕ h, then g9 = AND(g6, g7) whose inputs merge under a = b. Single-bit readers are mostly XOR-type (so "some reader is AND-type" is false); the constants come from gates reading both bits. **Atom, both leads agree: in the XOR-masked case the two masked wires must meet in a common gate (a forced "inputs merge"), or another merge occurs.**

### Update 10 — unconditional 3; masks-meet test
- Proved (`TwoKeyTopThree.lean`, `top_three_degenerate`): in every derivation the top tie makes 3 gates degenerate (AND, OR, first non-symmetric gate). Target is 6.
- "Constant gate has a successor" is false without a minimality hypothesis (unused gates allowed). Not formalised.
- Data, 134 width-3 families where readers + constant-successors give only 5: the sixth gate is always an AND-type gate whose two inputs merge under the tie. 89: the two masks directly; 33: two deeper wires; 12: one mask, one deeper wire.
- AND(a0,b0) and OR(a0,b0) are always computed directly in optimal circuits.
- Atom now: **masks-meet lemma** (stated, not proved): if all single-bit readers of the top pair are XOR masks, some AND-type gate has inputs that agree up to complement under the tie, one depending on a_top and one on b_top.

### Update 11 — per-step atom refuted on a toy; amortised form
- Machine lead: "first non-affine gate merges" fails (431 counterexamples). MasksMeet(c) is the same size as the remaining case, not smaller. Smaller dichotomy true on all 1915: (D1) affine-input AND gate not merging ⇒ count ≥ 6; (D2) none and count ≤ 5 ⇒ two non-affine wires merge. Neither proved.
- Two-key lead: toy (a,b,z; readers b⊕z, a⊕b⊕z; outputs a∧b, a∨b, z) has N=4, kill=4. "Mask cancellation costs two" is false for the bare function: unmasking to a literal is free in class count. Sorter structure must be used.
- Amortised potential Ψ = N − 2·(masked pairs). Needs: (P1) unmasked tie kills ≥ 6; (P2) ties do not create masked pairs unpaid; (P3) width-2 base N ≥ 8+2M. Fully masked pair then needs only kill ≥ 4, which is proved by hand.
- My caveat: in all optimal width-3 data AND/OR are read directly, so M=0 there and the 134 hard families fall under P1. P1 still contains the hard part.

### Update 12 — amortised potential withdrawn; atom restated as DegSix
- Two-key lead retracted Ψ = N − 2M (sign error: masked pair would need kill ≥ 8, not 4). P1–P3 void.
- Machine lead data: M = 0 in all 1915 width-3 and 73 width-2 circuits; no weight on partial masks gives a usable potential; ties can raise the XOR-reader count of other pairs.
- Atom, syntactic form **DegSix**: every cone-minimal sorter circuit (width ≥ 3, distinct gate classes) has a pair j and value c such that ≥ 6 gates have, after the tie, a constant input or two equal/complementary inputs. With Lemma D (kill ≥ that count, by acyclic merges; not in Lean) this gives `one_lemma` for such circuits. Bridge from families to such circuits not formalised.
- Seed adversary search timed out at r = 17, 18: no information.
- Pattern: every attempt to charge per pair type fails; the count that works is purely "gates whose inputs collapse". Open: why a sorter forces six such gates.

### Update 13 — DegSix tested
- Holds on all 3769 circuits (solver/resynthesis data, not uniform, uncertified): min over circuits of best-(j,c) count is 7 on optimal width 3, 6 on 18-gate, 7 on 19-gate, 6 at width 2. No circuit has ≤ 5 at every (j,c).
- Top pair alone fails off-optimum (5 in 4 circuits): the pair choice is necessary.
- Lemma D is already in Lean (`degenerate_drop` + `LocalDegen`); DegSix = `TwoKeyPairTieCount`, already wired to three-key separation. Only gap: cone reduction (Lean statement quantifies over all derivations, stronger than needed).
- No evidence of a non-local merge. Margin is thin (6 = bound) at width 2 and at 18 gates.

### Update 14 — literature tie-back; sub-claim MaskedTopReader; top-six adversary
- Literature (two-key lead, from memory, unverified): Blum 3n, Demenkov–Kulikov 3n−o(n), Find–Golovnev–Hirsch–Kulikov (3+1/86)n all hit "substituted variable feeds only XOR gates" and resolve it by a substitution that stays in the function class (other variable / affine / quadratic). **Sorters are not closed under affine substitutions; only same-pair ties are known to stay in class.** That is the precise gap.
- Ways out: (a) enlarge the class to one closed under the needed substitutions; (b) sorter semantics.
- Top pair: kill ≥ 3 + |R'| (R' = readers of the second top variable). Done if |R'| ≥ 3; 5 if a reader is AND-type (distinctness caveat); stuck at 4 when the single reader is XOR-type.
- First unprovable sub-claim **MaskedTopReader**: single XOR reader r = t' ⊕ h ⇒ two further gates degenerate under the tie. Missing: two distinct "h meets h" gates rather than one shared.
- Adversary for top-six (annealing + SAT neighbourhood search, m = 3, 4): ~5000 neighbourhoods UNSAT, 0 counterexamples; exact solves UNKNOWN. Heuristic evidence only.

### Update 15 — shear class leaks; refined MaskedTopReader
- Reduction: if any gate recomputes ±t' (unmasks to the literal), its consumers are degenerate (`degen_of_lit_input` counts functional readers); with two consumers the count is 6. So the stuck case is: single XOR reader r = t' ⊕ h AND no gate computes ±t'.
- Shear class (way a) fails: after u := c the residual is the low sorter only on {h = c}; h need not have a short certificate (e.g. parity), so no bounded restriction recovers a sorter. Closure fails.
- Two-branch count: every low output is forced to combine r with h-information (a "meeting"), but nothing forces the meeting gate to be locally degenerate; it may merge non-locally or not die.
- Atom now: in the stuck case, two meetings are local (twin or constant input) or non-local merges. Unchecked on data whether the hypothesis even occurs in small sorters.
- Recurring obstruction, third appearance: an arbitrary mask function h with no structure (three-key O2, masks-meet, shear closure).

### Update 16 — Lean test harness; circuit layer; exactly-6 configurations
- `CircTest.lean` (computable `degCount`, `maxDeg`, `isSorter`), `lake exe degsix`: agrees with Python on all 3769 circuits, all are sorters. Link `degCount` ↔ `LocalDegen` NOT proved (stated in file header).
- `CircuitLayer.lean`: `lemmaD_local`, `DegSix := TwoKeyPairTieCount`, `degSix_imp_pairSix`, `strictSeparation_three_of_degSix`. Open Props `MaskedTopReader(Local)` are narrower than the prose claim (stated on S, not on U = S|t=0); follow-up needed.
- Exactly-6 circuits (14 at width 2, 1 at width 3): six = readers (2–4) + successors of constant gates (2–4). No merged-input gate in any tight circuit; ≥ 2 constant-successors in every one.
- SAT adversary (D ≤ 5 everywhere): no answer yet at width 2 (700 s) or width 3.
- Build 5859 jobs; sorry lines unchanged.

### Update 17 — stuck case tested in Lean (`lake exe masktest`)
- Hypothesis (single XOR reader of t' in the restricted circuit, no gate recomputes ±t') occurs: 371/7660 cases at 17 gates, 212 at 18, 137 at 19 (width 3); 41/292 at width 2.
- Width 3: refined claim (two more beyond 3+1, local or non-local) holds in all 720 cases. Purely local in 718; 2 exceptions (19 gates) use one non-local merge at the top tie.
- Optimal circuits: always 5 constant-input + 1 twin-input.
- Exe outputs are computations, not theorems (Nat-table ↔ `LocalDegen` bridge unproved).

### Update 18 — shapes of the stuck case; Astra lemma
- Optimal width-3 stuck cases (371): 4 shapes; always exactly one twin gate with r as an input (S1/S3 = masks meet, 232 cases). Off optimum ~20 shapes each; "twin at r" fails in 2/212 (18 gates), 12/137 (19 gates). No small shape classification for general circuits.
- The 2 non-local exceptions are one 19-gate circuit: top (5,5), middle (8,8), bottom (5,5). Pair choice rescues it.
- Astra: `twoKey_constant_three_add_one` (≥ 3m+1 classes depend on remaining top bit under a mask hypothesis); Astra says it does not give six losses under a tie.
- Reading: local structure is clean only at the optimum. A proof for all circuits cannot go through shapes at one fixed pair; it needs the pair choice (when top is weak, another pair is strong) or a trade-off (weak tie ⇒ extra gates).

### Update 19 — trade-off tables; candidate averaged statement
- Width 3, 4413 circuits (17–20 gates, non-uniform): **D_top + D_mid + D_bot ≥ 18 = 6w on every circuit**; D_top ≤ 5 ⇒ D_mid ≥ 8; best D = 6 only once, at r = 18; at r = 17 best D ≥ 7.
- Candidate **SumSix**: Σ_j max_c D_j(c) ≥ 6w. Implies DegSix by averaging. Untested at width 2 and ≥ 4.
- Σ_j D_j = Σ over gates of (number of pairs whose tie collapses it): a double-counting target, no pair choice needed.
- SAT adversary for D ≤ 5 everywhere: timed out at widths 2, 3. No conclusion.
- Astra: `der_exact_loss` (AstraLoss.lean): exact class loss = gates trivial or merging non-locally.

### Update 20 — SumSix double counting, first pass (hand analysis)
- Per pair, any position: ≥ 2 readers forced (being formalised as `pairReaders_two`). Σ ≥ 2w.
- Non-top pair not XOR-masked: ≥ 3 (pair-only gate + its consumer + second reader; or AND-type reader + consumer). Σ ≥ 3w − 1 if no pair is masked.
- Gap to 6w: 3 per pair (4 per masked pair). Sources of the excess on data: cascades beyond the first, twins, and gates counted for several pairs (a gate reading literals of two pairs). The last is invisible per pair; next lemma to try is a lower bound on two-pair gates.
- Machine lead: bridge step (a) proved (`CircTestBridge.lean`).

### Update 21 — SumSix across widths; per-gate view; circularity warning
- SumSix false at width 2 (optimal 9-gate sorters: 6+5 = 11 < 12). Holds for w ≥ 3 on all held circuits (4413 at width 3; repo circuits w = 3–8, excess 1 … 2w−3). Weak form Σ ≥ 6w−1 still gives some pair ≥ 6.
- Repo circuits: interior pairs give 7 (8 in msb); the weak pairs are the two ends.
- Per-gate: at width 3 almost every gate is counted for exactly one pair (94 of 32555 uncounted, never 3 times; Σ D − r = 1 or 2 on optimal circuits). So Σ_j D_j ≈ r.
- **My warning**: Σ_j D_j ≈ gate count means SumSix ≈ "r ≥ 6w", i.e. the bound we want, restated. It is not an easier statement. What it does give: gates partition by the pair whose tie kills them; the claim becomes "each bit level owns ≥ 6 gates on average", ends weaker, interior 7.

### Update 22 — two readers per pair proved; InteriorSix; case analysis started
- Proved (`PairReaders.lean`): `pairReaders_two` — every pair, every derivation, two distinct reader gates; Σ_j ≥ 2w; `sumSix_imp_degSix`.
- `InteriorSix.lean`: open Prop `InteriorSix` (fixed pair j = 1 loses ≥ 6); proved `strictSeparation_three_of_interiorSix`. No pair choice.
- `TwoKeyCases.lean` (three-key lead): `first_nonsym_reads`, `caseA_three`, `caseA_succ`, `caseA1_four` — case A (direct AND/OR readers) gives 3, 4 with a successor. No STATUS text yet.
- Astra: exact loss (incl. non-local) has best pair ≥ 7 on all 4417 width-3 records; SumSix confirmed false at w = 2, true on held w = 3–8.
- Interior pair has three uses of the pair (select at j; tie case AND/OR; direction for lower bits). Open core **InteriorUses**: the three uses need pairwise distinct collapsing gates; masking could merge them.
- Searches for top-pair D ≤ 5 at width 3: 0 of 58 in three runs (inconclusive).

### Update 23 — local InteriorSix REFUTED (Astra)
- `AstraInterior.lean`, `astraInterior_tables` (kernel-checked): a 36-gate width-3 sorter, distinct classes, whose middle pair has only 4 locally degenerate gates under either tie. Exact class loss there is 11 / 12 (non-local merges).
- My check with the Lean defs, (local c=0, local c=1, exact c=0, exact c=1): top (12,12,14,14), middle (4,4,11,12), bottom (16,16,17,17).
- Consequences: `InteriorSix` as stated (LocalDegen count at pair 1) is false, by Astra's hand transfer to `Der` (bridge not formal). `strictSeparation_three_of_interiorSix` is therefore vacuous. Changed statement to record in the final report. DegSix (some pair, local) still holds on this circuit via top/bottom. `one_lemma` (class loss) is untouched.
- Lesson: local collapse at a FIXED pair is not forced; masking by parities of other levels hides a pair locally. Viable forms: exact loss at a fixed interior pair (≥ 6), or local with pair choice.
- InteriorUses ("three uses need distinct locally collapsing gates") is false for the same reason.

### Update 24 — exact-loss restatement; case analysis report
- `InteriorSix` marked REFUTED in Lean; `InteriorSixExact` (class loss ≥ 6 at fixed pair 1) open, with `strictSeparation_three_of_interiorSixExact` proved. It is `TwoKeyPairSixFrom1` with j fixed.
- Function-level accounting: loss = |D| − |new| (D = classes depending on the pair; new = images that are non-trivial and not already present). By hand: loss ≥ 3 at a non-top pair, ≥ 4 if no output at j is a reader. **No bound on |new|; no smaller piece isolated — the sub-claim has become the statement itself.**
- Case analysis, top pair, local counts (`TwoKeyCases.lean`): case A 3; A1 4; A with distinct successors 5; case B only 1 local. **A-thin** (AND/OR are sinks, two single readers): true top value is 5 at width 2 (9 circuits), so a top-pair-only local proof cannot reach 6. Optimal repo circuits at width 2, 3 are case B.
- Stopping-point note: local, fixed-pair, summed and amortised forms have each been either refuted or shown equivalent in strength to the target. Remaining live form: class loss ≥ 6 for some (or an interior) pair.

### Update 25 — case I/II write-up; minimal-counterexample frame in Lean
- Three-key lead: case I counts 3/4/5 in Lean, not closed (needs pair choice and cone-minimality); case II target stated as class loss (two beyond readers + outputs).
- `MinCex.lean` (two-key lead, standard axioms per lead): in a minimal violation of 6m−4, every tie at every pair and both values loses between 2 and 5; top pair between 4 and 5 (`minCex_frame`). Open Prop `NoMinCex`; proved `sixMinusFour_of_noMinCex`, `strictSeparation_three_of_noMinCex`. Same strength as the one lemma's use, but gives all 2m constraints at once.
- Not yet extracted: quadrant argument (00/11 nearly injective vs 01/10 collapsing); joint double count gives no contradiction by itself.

### Update 26 — local DegSix and SumSix REFUTED (Astra); long-key data
- `AstraAllPairs.lean`, `astraAllPairs_tables` (kernel-checked): 74-gate width-3 sorter, distinct classes, every gate feeds outputs, with exactly 5 locally degenerate gates at EVERY pair and both tie values (sum 15 < 18). First six gates are XORs encoding all inputs across levels.
- My recomputation with the Lean defs (local0, local1, exact0, exact1): top (5,5,23,20), middle (5,5,25,24), bottom (5,5,24,19).
- Refuted (table level; transfer to `Der` by hand, bridge not formal): `TwoKeyPairTieCount` = `DegSix`, `SumSix`, `InteriorSix`, MasksMeet, InteriorUses. The implications from them to separation are vacuous. To be listed as changed statements.
- Intact: `one_lemma` (`TwoKeyPairSixFrom1`, class loss), `InteriorSixExact`, `NoMinCex`. Exact losses in this circuit are 19–25.
- Lesson: every local (gate-input) count is defeated by XOR re-encoding of the inputs at the cost of extra gates. Local structure is only forced near the optimum. A proof must count classes, or trade gate count against local count.
- Long keys (ladder lead): all two-key designs ≥ 7m−4; middle ties lose 7 at m = 8–64; one level gadget exactly 7 (6 UNSAT); two-level 13/12 timeout; resynthesis at m = 8, 16 found nothing smaller.

### Update 27 — retarget to class loss; MinCex consequences
- Refuted Props marked in Lean (DegSix, SumSix, TwoKeyPairTieCount, InteriorSix); formal negation pending bridge (b),(c).
- `TwoKeyCases.lean`: `loss_of_local_add`, `caseA_succ_merge_six` (case A with successors + one more degenerate gate of any kind ⇒ top tie loses ≥ 6).
- Exact accounting: loss_j = 2 + #{lower residual outputs already in S} + (internal pair-dependent classes − their new images). Output dependence on pairs is quadratic (m(m+1)) while N is linear.
- In a minimal counterexample: case A with successors ⇒ lost set at the top is exactly those five gates; case II pair ⇒ ≤ 3 readers and nothing else lost at either tie.
- Trade-off target (unproved, not isolated further): tie at j loses ≤ 5 ⇒ ≥ c·(m−j) internal classes depending on pair j map injectively to new classes; summed over j this exceeds 6m−5.
- Merge conflict (doc comments) resolved by hand; build 5887 jobs.

### Update 28 — InteriorSixExact REFUTED at width 3 (Astra); Der bridge
- `AstraExact.lean`, `astraExact_tables` (kernel-checked): 128-gate width-3 sorter losing exactly 5 classes at the middle pair under both ties. My recomputation (local0, local1, exact0, exact1): top (54,40,65,52), middle (4,4,5,5), bottom (48,44,53,53).
- So class loss at a FIXED interior pair is not forced either (table level; Der transfer by hand). `InteriorSixExact` refuted; `strictSeparation_three_of_interiorSixExact` vacuous. Changed statement.
- Live: `one_lemma` = `TwoKeyPairSixFrom1` (some pair, class loss) and `NoMinCex`. RISK: the same trick at all pairs at once would refute `one_lemma` as stated. Its only use is N ≥ 6m−4, which `NoMinCex` states directly and which a large padded circuit cannot refute. Fallback if that happens: make 6m−4 (NoMinCex) the single assumed statement.
- Machine lead: `CircTestDer.lean`, `der_of_red` — a `Theta.Der` from any reduced gate list (bridge step b).

### Update 29 — fallback prepared (`TheLemmaWeak.lean`); honest position
- `TwoKeySixMinusFour` (∀ m ≥ 2, two-key sorter families have N ≥ 6m−4) ⇔ `NoMinCex`; implied by `TwoKeyPairSixFrom1`; gives `strictSeparation_three_of_twoKeySixMinusFour`. No sorry; axioms checked by me (standard) for the older twin `strictSeparation_three_of_sixMinusFour`.
- `InteriorSixExact` marked refuted. `TheLemma.lean` not switched (one_lemma not refuted).
- Machine lead: `degAtIdx_of_local` (LocalDegen gates are counted by the table test) — bridge (c) one direction.
- First possible counterexample: width 3 with N ≤ 13 (`SortFamBound 2 3 14`), a finite statement; best known circuit 17.
- Position: every "per-tie" decomposition except the unrestricted pair-choice one is refuted, and that one is at risk. The robust open statement is the plain two-key bound 6m−4 (proved so far: 4m by step4; base 8 at m = 2). The tie analysis survives only as a tool inside a size-bounded (minimal counterexample) argument.

### Update 30 — formal refutation of the local forms
- `AstraRefute.lean`: `not_twoKeyPairTieCount` (axioms standard, printed by me), via the gate-list ↔ `Theta.Der` bridge (`CircTestDer.lean`). `AstraRefuteCor.lean`: `not_degSix`, `not_sumSix`, `not_interiorSix`. These are now theorems, not hand transfers.
- Exact loss near the optimum (width 3 and 4, r − r_opt ≤ 3): every held circuit has a tie losing ≥ 7. Per-pair minima: top 6, interior 7, bottom 5.
- Class-level SAT adversary at width 3 (every tie ≤ 6): no answer in 3600 s.
- Merge conflicts (comments, root imports) resolved by hand; build 5897 jobs.

### Update 31 — `one_lemma` CHANGED: TwoKeyPairSixFrom1 refuted (Astra); now the plain bound
- `AstraFive.lean`, `astraFive_tables` (kernel-checked): 224-gate width-3 sorter, distinct classes, losing exactly 5 classes under every one of the six ties. My recomputation (local0, local1, exact0, exact1): top (5,5,5,5), middle (4,4,5,5), bottom (4,4,5,5). Transfer from tables to `N` by hand (bridge covers the local count only so far).
- **Old** `one_lemma : TwoKeyPairSixFrom1` (some pair tie loses ≥ 6 classes, width ≥ 3). **New** `one_lemma (m) (hm : 3 ≤ m) : SortFamBound 2 m (6*m − 4)` (TheLemma.lean:30). **Why**: old statement refuted; it was only used to derive the new one, which is weaker and cannot be refuted by large circuits. Equivalent: `NoMinCex`.
- `twoKey_six_minus_four`, `piece_seed14`, `strictSeparation_three_all` rederived; axioms of the last: standard + sorryAx. Build 5899 jobs, sorry lines: Statements 48/58/71, Open 17, TheLemma 30.
- No per-tie statement survives without a size bound. Tie arguments are valid only inside `MinCex` (N ≤ 6m−5).

### Update 32 — post-switch
- Refuted Props marked (table level): TwoKeyPairSixFrom1, TwoKeyTopSixFrom1, TwoKeyPairTieSixDegenerate, TwoKeySixResidualOpen. Not marked: `TwoKeyTopSix` (widths ≥ 4; no refutation known).
- Width-3 counterexample would have N ≤ 13; all six residuals are width-2 families with 8 ≤ N ≤ 11, the two top ones ≤ 9. With `Width2Nine` (N ≥ 9 at width 2; search-supported, not kernel-checked) both top residuals are optimal with top loss exactly 4.
- Structured route for width 3 (plan only): classes determined by top-pair cofactors drawn from two optimal width-2 families; needs `Width2Nine` and a classification of optimal width-2 families in Lean. This is structured enumeration — near the brute force the user ruled out; flag before starting.
- No lemma "all ties lose ≤ 5 ⇒ N large" found; expected shape is a trade-off with N on both sides; no counting invariant yet.

### Update 33 — pair rule (already refuted as stated); width-3 seed split
- Ladder lead (worked before the refutations landed): rule "j = 1" gives local count ≥ 6 on all 4413 width-3 circuits and 39 long/repo circuits m = 3..8 (interior pairs 7–8 at m ≥ 4); all other rules fail somewhere. `PairRuleProp.lean`: `TwoKeySecondPairCount`, `pairCount_of_second`. **But `TwoKeySecondPairCount` is false**: it implies `TwoKeyPairTieCount`, and `not_twoKeyPairTieCount` is proved. Valid only as data about near-optimal circuits.
- Three-key lead, `TwoKeySeed14.lean`: `seed14_of_base9 : TwoKeyBase9 → PairFiveAt3 → SortFamBound 2 3 14`; `seed14_frame`: under `TwoKeyBase9` a width-3 family with N ≤ 13 has N = 13, both top residuals exactly 9 classes, every tie loses ≤ 4. Open: `TwoKeyBase9` (width 2 needs 9; proved 8), `PairFiveAt3` (size-bounded: N ≤ 13 ⇒ some tie loses ≥ 5).
- `PairFiveAt3` is the first size-aware per-tie statement; no known family violates it.

### Update 34 — Astra: claimed hand proof of 5 at any interior pair (UNVERIFIED)
- `data/astra/PAIR_FIVE.md`: claim — in any two-key sorter of width ≥ 3, at each interior pair some tie value loses ≥ 5 classes, no size bound. Sharp by the 224-gate circuit. Only Boolean slice facts are machine-checked (`AstraSlice.lean`). Would give `PairFiveAt3`, and with `TwoKeyBase9` the width-3 seed 14.
- Under review/formalisation by the three-key lead. Not counted as proved.
- If it holds: size-free 5 per interior tie (so 5m − O(1) for two keys, up from 4m), and the remaining atom is exactly one class per level under a size bound: N ≤ 6m−5 ⇒ some tie loses ≥ 6.

### Update 35 — old `one_lemma` formally refuted
- `AstraFiveRefute.lean`: `not_twoKeyPairSixFrom1` (class-loss bridge `CircTestLoss.lean`). Axioms printed by me: see commit. The change of `one_lemma` on 2026-12-21 is now backed by a Lean theorem, not a hand transfer.
- Class-level SAT adversary logs at r = 20, 24, 28 (every tie ≤ 6): empty so far.

### Update 36 — review of Astra's five-loss argument: no fatal gap (NOT yet in Lean)
- Three-key lead's line-by-line review: every step holds by hand; two minor omissions (both closable); the argument uses only higher bits, so it covers every NON-TOP pair including the bottom; top pair excluded. Formal gaps: essentiality lemma for `Der`, slice lemmas, "pair enters only through readers" closure, budget case split, and a dual bridge for tie value 1. Several hundred lines.
- If formalised: every non-top tie loses ≥ 5 at some value ⇒ two-key N(m) ≥ 5m − 2 (from base 8), up from 4m. Not enough for three keys beyond width 4 (needs 6m − 4).
- Atom **SixthClass** (= NoMinCex with 5 available): N ≤ 6m−5 ⇒ some tie loses ≥ 6. Gap is exactly one class per level, size-aware. Candidate sources of the sixth: third reader; X = output ⊕ literal; constant successor; non-local merge.
- `TwoKeyBase9` route: at width 2 residuals have ≤ 5 classes; with bottom-five, bottom residual has ≤ 3; kernel search with both cofactor constraints (untested size).
- Formal `not_twoKeyPairSixFrom1` (axioms standard, printed by me).

### Update 37 — size-aware interior statement in Lean; inflation data
- `PairRuleProp.lean`: `InteriorSixSmall` (open: N ≤ 6m−5 ⇒ tie at j = 1 loses ≥ 6 at some value), `noMinCex_of_interiorSixSmall`, `sixMinusFour_of_interiorSixSmall` (with the width-3 seed 14). Standard axioms per lead. Untestable directly: its hypothesis describes a counterexample.
- Proxy data: interior exact loss is 7 (8 in 8-slope designs) for all base circuits m = 3..8, and stays 7 under greedy inflation by up to 40 gates (200 at width 3). Limitation: local moves keep the original readers; Astra's construction is not reached by them.
- Astra: `AstraPrefix.lean` (two prefix readers per non-top output and masked output) — part of the five-loss formalisation; split with three-key lead recorded.

### Update 38 — interior loss 5 at only 20 gates (Astra)
- `AstraSmall.lean`, `astraSmall_tables` (kernel-checked): 20-gate width-3 sorter (optimum 17) with exact loss 5 at the middle pair, both values. My recomputation (local0, local1, exact0, exact1): top (8,8,8,8), middle (4,4,5,5), bottom (7,7,7,7).
- Construction: readers x = a ⊕ G, y = b ⊕ T with T, G from the top pair; only x, y, the middle swap and the two middle outputs vanish.
- Consequences: the ladder lead's "interior loss flat at 7 under inflation" was an artefact of its move set (as it warned). Three extra gates suffice to drop a fixed interior pair to the size-free minimum 5. The best tie in this circuit is still 8.
- So a size-aware FIXED-pair statement has little slack: the trade-off "loss 5 at a pair costs ≈ 3 gates" is cheap. SixthClass must use pair choice AND the size bound together: making every tie ≤ 5 at width 3 took 224 gates; the question is the minimum.

### Update 39 — masked readers at long keys (ladder lead)
- Astra's trick generalises: for every m = 3..8 and interior j, a sorter of size 7m + j − 2 with exact loss 5 at pair j (both values); pairs above lose 8, pairs below 7. Cost +3 gates at j = 1 for every m. Fixed-pair size-aware statements have no slack at any length.
- Masking does not stack: a masked pair that also carries the prefix comparison loses 9 by hand. No construction reaches max-tie loss ≤ 6 at m = 4, 6, 8; every circuit built has max-tie 7 or 8. All-ties ≤ 5 known only at width 3 with 128–224 gates.
- Reading: evidence for SixthClass with pair choice (small circuits have a tie losing ≥ 6, in fact ≥ 7 on everything built). Not a proof; constructions are by hand, not adversarial searches.

### Update 40 — all six ties at loss 5 with 54 gates (Astra)
- `AstraCompact.lean`, `astraCompact_tables`: width-3 sorter, 54 gates, exact loss 5 at every tie (recomputed by me: (5,5) ×3). Down from 224; optimum is 17, so 3.2× optimal.
- Slack for SixthClass at width 3: counterexample needs N ≤ 13; all-ties-≤-5 currently needs ≤ 54. Gap between 13 and 54 is the room left; expect Astra to keep lowering it.
- Adversarial target list posted in ASTRA_CHANNEL.md (user request).

## Update 41 (2026-12-21)

Astra, target 1: `AstraSharedFive.lean` (`astraSharedFive_tables`, kernel-checked). Width-3 two-key sorter with 39 gates, exact loss 5 at all six ties (34 classes remain each). Down from 54. Recomputed by `#eval`: length 39, sorter, reduced, remaining 34 ×6. Build 5919 jobs. Unknown region at width 3 is now 14..38 gates (optimum 17; `one_lemma` needs none at ≤ 13). Upper bound only.

## Update 42 (2026-12-21)

Machine lead: size-aware data (STATUS_twokey6.md). Held near-optimal circuits (w3 r=17–20: 4420; w4 r=24–27: 338) all have max-tie exact loss ≥ 7; sixth class mostly constant-successor. Not exhaustive.

Astra, target 1: `AstraCareFive.lean` — width 3, 26 gates, loss 5 at all six ties. `AstraCareSix.lean` — 23 gates, losses 6/5/6. Both kernel-checked; recomputed by `#eval`. Build 5923 jobs. So at width 3 "some tie loses ≥ 7" fails at 23 gates and "some tie loses ≥ 6" fails at 26. `one_lemma` at width 3 needs "≥ 6" only at ≤ 13 gates (optimum 17). Remaining window for all-ties-≤5: 14..25.

## Update 43 (2026-12-21)

Astra: `AstraTwentySixLoss.lean` — width 3, 20 gates, losses top 6, middle 5, bottom 5 (kernel-checked; recomputed by `#eval`). Build 5925 jobs. So "some tie loses ≥ 7" already fails at optimum+3; the earlier sample (r=20: min max-loss 8) was not representative. All-ties ≤ 6 window: 14..19; all-ties ≤ 5 window: 14..25. Here the top pair is the only tie losing 6.

## Update 44 (2026-12-21)

Astra: `AstraFourMask.lean` — width 4, 28 gates (= 8m−4; optimum 24 = 7m−4), exact losses 6,5,6,6 at both tie values (kernel-checked; `#eval` recomputed length, sorter, reduced and the first three pairs). Build 5927 jobs. `data/astra/masked_chain.py` (Astra's script, not run by me) reports the same design at widths 3–8: 8m−4 gates, max loss 6; widths 5–8 are computation only. So "some tie loses ≥ 7" fails at one extra gate per key bit, at every width tested. All-ties ≤ 5 at width 4: open.

## Update 45 (2026-12-21)

Machine lead: `CareFive22.lean` — width 3, 22 gates, exact loss 5 at all six ties (kernel-checked; recomputed by `#eval`: 22, sorter, reduced, 17 remaining ×6). Found by care-set shrink from `astraCareFive`. Build 5929 jobs. All-ties ≤ 5 window at width 3: 14..21 (optimum 17).

## Update 46 (2026-12-21)

User direction: long keys; split the sixth-class atom further. Posted (ASTRA_CHANNEL.md): per-bit split S1–S5; block-tie route (`Superadd`, `BlockSix a`: with certified s(4)=24, s(5)=31 would give 6m for m ≥ 12 — base values not yet confirmed as certified); and, from the machine lead's data, pieces (D) lost sets of different levels disjoint (top/level-1 share ≤ 1) and (V) ≥ m−2 classes lost at no tie, with D + V + Five ⇒ 6m−4. All are proposals: unproved, D and V supported only by width-3 circuits (39, 26, 22 gates). `DEPENDENCY.svg/png` added. Machine lead: in all held all-ties-≤5 circuits every tie loses exactly 2 outputs + 2 readers + 1 swap.

## Update 47 (2026-12-21)

Two-key lead: `SixthSplit.lean` (no sorry/axiom; I printed axioms of `s3_exact`, `sixthSplit_assembly`: standard only). Props `S1 m0`, `S2`, `S4`, `S5 m0`; proved `s3_exact` (minimal counterexample has N = 6m−5, the S2 tie loses exactly 5, residual extremal) and `sixthSplit_assembly : S1 m0 → S2 → S4 → S5 m0 → ∀ k, SortFamBound 2 (m0+k) (6(m0+k)−4)`. Wording changed from my channel note (recorded in file header): S2 interior pairs and some tie value; S4 as inclusion (lost gates are outputs/readers/swap); S5 over both values and every derivation. Build 5931 jobs. S2, S4, S5 are open; S4 supported by three width-3 circuits only.

## Update 48 (2026-12-21)

Two-key lead: `LostSets.lean` (no sorry; axioms of `lostSets_assembly`, `strictSeparation_three_of_lostSets` printed by me: standard only). Props `FiveNT` (every non-top level has a tie value losing ≥ 5), `Disj` (for N ≤ 6m−5: lost sets of distinct non-top levels disjoint; top disjoint from levels ≥ 2 and sharing ≤ 1 with level 1), `Surv` (for N ≤ 6m−5: ≥ m−2 gates lost at no level). Proved `union_card` (≥ 5m−2) and `lostSets_assembly : FiveNT → Disj → Surv → SortFamBound 2 m (6m−4)` for m ≥ 3, no induction. Build 5933 jobs. Note: `FiveNT` includes the bottom level, which PAIR_FIVE's text does not cover as written. All three Props open.

## Update 49 (2026-12-21)

Ladder lead: `BlockRoute.lean` (no sorry; scan flagged a comment only; axioms of `sixMinusFour_of_blockSix`, `sixMinusFour_of_superadd` printed by me: standard). Props `BlockSix a`, `Superadd`. Proved: `BlockSix a` + bound at a consecutive base widths ⇒ `SortFamBound 2 m (6m−4)` for all m ≥ M0; `Superadd` + `SortFamBound 2 4 24` + `SortFamBound 2 5 31` ⇒ bound for m ≥ 12. Build 5935 jobs. Data (`lake exe blockloss`; exact at m=4,5, sampled at m=16–128): per tied bit, top block of a pairs: standard design 7.0 (min 6.75), Astra's masked chain 6.0 at a=1 but ≥ 8.0 at a ≥ 2. Two designs only; evidence, not a bound. Base values 24 and 31: certification status not yet reported.

## Update 50 (2026-12-21)

Ladder lead (STATUS_longkeys.md): (0) s(4)=24 and s(5)=31 are NOT certified; even s(3) ≥ 14 is open (solver runs unfinished; solver UNSAT would not be a Lean proof). So `sixMinusFour_of_superadd` has unproved base hypotheses that are stronger than `one_lemma` at those widths; the Superadd route is not usable as stated. (1) Block-tie loss, K=10 sample, m=16–128: standard 7a exactly; Astra chain 6 at a=1, 8a+1 at a ≥ 2. Correction to Update 49: sampled loss is an UPPER bound on true loss (tied count on a subset can only be lower); validated equal to exact at m=4,5 only. (2) The lost classes under a block tie do not contain a top-block-only sorter; 3a–4a of them are carry/selector gates. `BlockSix a` in Lean is an existential form (some smaller family with 6a fewer classes), weaker than the concrete block tie. Added `sixMinusFour_of_superadd_window`. Build 5935 jobs. Also posted: contradiction-from-long-keys (Glue) question.

## Update 51 (2026-12-21)

Ladder lead: `sixMinusFour_of_blockSix23 : BlockSix 2 → BlockSix 3 → ∀ m ≥ 4, SortFamBound 2 m (6m−4)` and `strictSeparation_three_of_blockSix23 : BlockSix 2 → BlockSix 3 → ∀ W ≥ 1, StrictSeparation 3 W`, using only the proved width-2 base (axioms printed by me: standard). `BlockSix a` as stated: every two-key family at width m+a with N + 5 ≤ 6(m+a) has SOME width-m family with N' + 6a ≤ N (existential; carries the size hypothesis). Build 5935 jobs.

Machine lead (`lake exe grow lost`, 4432 width-3 and 340 width-4 circuits): `Disj` and `Surv` WITHOUT the size hypothesis fail on almost all circuits, including optimal ones (r=17, 24): gates lost at two non-top levels are typical; most optimal circuits have 0 never-lost gates. They hold only on the five all-ties-5 circuits. No held circuit meets N ≤ 6m−5, so the data say nothing about `Disj`/`Surv` as stated; but the route has no supporting evidence and is downgraded. Error in that report: it says two-key width-3 N ≥ 14 is proved (`Cell32Fourteen`); that theorem is `SortFamBound 3 2 14` (three keys, width 2). Two-key width-3 ≥ 14 remains open.

## Update 52 (2026-12-21)

Ladder lead (`lake exe blocklossall`, exact over all rows, w ≤ 8, all held designs incl. Astra's and 1915 optimal width-3 circuits): best block-tie loss (max over block position and tie vector) is ≥ 13 for a=2 and ≥ 20 for a=3 on every circuit, always attained at the top block. Worst (min over position/vector) is 11 for a=2 (chain designs, four_mask) and 19 for a=3, so "every position and vector loses 6a" is false; the choice is needed. Caveat recorded by the lead: `BlockSix a` carries the size hypothesis N ≤ 6(m+a)−5, so it is implied by `one_lemma` and cannot be tested directly; held circuits are all larger. `LongCircs.lean` added. Build 5937 jobs.

## Update 53 (2026-12-21)

Machine lead: `NonTopFive18.lean` — width 3, 18 gates, non-top ties lose 5, top loses 7 (kernel-checked; recomputed by `#eval`: remaining 11,11,13,13,13,13). S4 (exact-5 non-top tie loses 2 outputs + 2 readers + 1 swap) holds on every held circuit, widths 3–8 (≈4060 ties). At width ≥ 4 no circuit held or found by repair/anneal has all non-top ties ≤ 5: some level j ≥ 2 always loses ≥ 6 (parity accumulator collapses). New candidate `DeepSix` (my wording, posted to channel, not yet in Lean, untested adversarially): every two-key sorter of width ≥ 4 has a level j ≥ 2 with a tie losing ≥ 6, no size hypothesis. Build 5939 jobs.

## Update 54 (2026-12-21)

Two-key lead: `DeepSix.lean` (no sorry; axioms of `strictSeparation_three_of_deepSix4`, `strictSeparation_three_of_deepSix_block` printed by me: standard). Props `DeepSix` (width ≥ 4: some level j ≥ 2 and tie value with exact loss ≥ 6; no size hypothesis), `DeepSixSmall` (same with N ≤ 6m−5), `BlockSix2At2` (finite instance). Proved: `deepSix_step`, `deepSix_from_width3`, `deepSix_from_width4`, `base4_of_base3`, `base4_of_blockSix2At2`, `strictSeparation_three_of_deepSix4 : DeepSixSmall → SortFamBound 2 4 20 → ∀ W ≥ 1, StrictSeparation 3 W`, `strictSeparation_three_of_deepSix_block`. So three keys at every width reduces to `DeepSixSmall` + one finite fact (width 4 ≥ 20, or `BlockSix2At2`, or width 3 ≥ 14). Build 5941 jobs. `DeepSix` is supported by all held circuits at widths 4–8 but has had no completed adversarial search.

## Update 55 (2026-12-21)

Two-key lead: `DeepChain.lean` (no sorry; axioms printed by me: standard). Proved `strictSeparation_three_of_deep_pair_base9 : DeepSixSmall → PairFiveAt3 → TwoKeyBase9 → ∀ W ≥ 1, StrictSeparation 3 W` and `deepSix_of_A_C : DeepA → DeepC → DeepSix`. Open Props: `DeepA` (deep levels: some tie loses ≥ 5, and an exact-5 tie loses only outputs/readers/swap), `DeepC` (some deep level loses a gate of another kind). Build 5943 jobs. Three keys at every width now reduces to three open statements: `DeepSixSmall` (or DeepA + DeepC), `PairFiveAt3`, `TwoKeyBase9`. Diagram updated.

## Update 56 (2026-12-21)

Three-key lead: `InteriorFiveDual.lean`, `InteriorFiveSeed.lean`, `InteriorFiveBridge.lean` (no sorry; lead reports standard axioms; not printed by me). Open Prop `NonTopFive` (every non-top pair, bottom included, width ≥ 2: one tie value loses ≥ 5). Proved from it: `pairFiveAt3_of_nonTopFive`, `twoKey_five_m_of_nonTopFive` (5m−2 for m ≥ 2), `fiveNT_of_nonTopFive`, `s2_of_nonTopFive`; and the dual bridge `N_dual_embIns`/`N_dual_embAt` (tie at 1 = dual tie at 0). Gaps toward `NonTopFive` itself: reader closure, budget case split, assembly (essentiality and slice lemmas done by Astra). The paper argument does not give the "types" of the five; typing needs a separate step. Build 5949 jobs.

## Update 57 (2026-12-21)

Posted (ASTRA_CHANNEL.md) a split of `DeepC` by reader shape: C-shape (readers are both-reader / AND-type / XOR-masked), C-const (successors of a reader that goes constant are lost), C-masked (all readers XOR-masked at a deep level still forces a non-S4 loss). Not yet in Lean; untested.

Machine lead (`lake exe grow block`, exact; widths 3–6; 4434 / 341 / 7 / 7 circuits; plus block-targeted annealing at width 4, 3 runs): best block loss per circuit is ≥ 13 (A=2, target 12) and ≥ 20 (A=3, target 18) on every circuit; the search found nothing below the optimal-circuit values (14 and 20 at width 4). No counterexample to `BlockSix 2/3` without the size hypothesis. Pattern per tied level: 2 outputs + 2 readers + 1 swap + 2 constant successors. The Cell32Fourteen sentence is corrected. Build 5949 jobs.

## Update 58 (2026-12-21)

Two-key lead: `DeepCShape.lean` (no sorry; axioms of `deepSix_of_A_pieces`, `reader_lost`, `lost_of_const_input` printed by me: standard). Proved: `unary_cases` (a reader restricts to a constant or ± its co-input), `lost_of_const_input` (a gate with an input going constant is lost), `reader_lost` (every reader of the tied level is lost), `deepC_of_pieces`, `deepSix_of_A_pieces : DeepA → CPieces → DeepSix`. Open Props: `CConstSuccAt j` (a reader going constant has a non-S4 successor), `CMaskedAt j` (no reader goes constant ⇒ a tie losing ≥ 5 loses a non-S4 gate), bundled as `CPieces` (some deep level carries both). Wording changes from my channel note recorded in the file header (R1–R3 collapsed into "some reader goes constant" vs not; both pieces at the same level). Build 5951 jobs. Three keys at every width now follows from DeepA, CPieces, PairFiveAt3, TwoKeyBase9.

## Update 59 (2026-12-21)

Machine lead (`lake exe grow deep`, exact, widths 4–8; 1364 / 42 / 56 / 50 / 96 deep ties): no deep tie in any held circuit has all readers XOR-masked (so `CMaskedAt` has no instance to test); every deep tie with loss 5 is at the bottom level; no interior deep level (2 ≤ j ≤ m−2) loses ≤ 5; at loss ≥ 6 the extra class is a successor of a reader that went constant (~95%) or a third reader (S4-type). Consequence: `DeepC` as stated ("a non-S4 gate is lost") can fail where `DeepSix` holds (third-reader cases); asked the two-key lead to restrict to interior deep levels and add the third-reader counting branch. Build 5951 jobs.

## Update 60 (2026-12-21)

Two-key lead: `DeepInterior.lean` (no sorry; axioms of `deepSix_of_IA_const`, `deepSix_of_IA_IC` printed by me: standard). Interior deep level = 2 ≤ j ≤ m−2. Open Props `IDeepA`, `IDeepC` (some interior deep level where every tie losing ≥ 5 loses ≥ 6 or a non-S4 gate), `ConstReaderExistsAt j`, `IConstPieces`. Proved `deepSix_of_IA_IC`, `iDeepC_of_const`, `deepSix_of_IA_const`. `ConstReaderExists` replaces `CMasked` (old/new/why in file header). Lead's assessment: none of ConstReaderExists, CConstSucc, third-reader distinctness is provable from the sorter's function alone yet; an all-masked reader set is semantically possible.

Ladder lead: `DeepSplit.lean` (TypedFive + Carrier ⇒ DeepSix, proved) and `lake exe deepsplit` (exact, 494 circuits, widths 4–8, 2398 deep ties): DeepSix holds on all; every deep tie loses ≥ 5 typed gates; all 244 exact-5 ties are 2 outputs + 2 readers + 1 swap; "sixth gate merges with a pure-prefix class" FAILS as a universal statement (true only in MSB-first designs; LSB-carry designs merge with the carry from below or go trivial). Corrected carrier true on all data: an untyped gate depending on level j becomes trivial or merges with a class not depending on level j. Build 5955 jobs.

## Update 61 (2026-12-21) — `DeepSix` REFUTED

Machine lead: `DeepSixRefute.lean`, `not_deepSix : ¬ DeepSix` (axioms printed by me: standard). Witness `deepFive4`: width 4, 28 gates; exact losses per level (both values) 8, 9, 5, 5 — recomputed by me with `#eval` (length 28, sorter, reduced). Level-2 readers are XOR-masked (c ⊕ g16, d ⊕ that); found by annealing with a penalty forcing masked readers. A second witness at 31 gates. So the unrestricted deep-level statement is false; my candidate `NoIsolatedDeep` without a size limit falls with it. `DeepSixSmall` (N ≤ 6m−5) is not refuted (28 > 19) but, like every size-limited statement, cannot be tested. The cost moved to the top levels (8 and 9).

Block losses of the two witnesses (`lake exe blocklossall`, run by me): top block of 2 loses 17 and 20; block of 3 loses 24 and 27; worst block of 2 loses 10. `BlockSix 2/3` (top block) remain unbroken.

Two-key lead: `Isolated.lean` (no sorry; lead reports standard axioms): P1 `outJ_dead`, `swap_dead`; P3 `frontier_lost_untyped` (a non-dead gate with a dead gate input is lost and not S4-type) — my path argument checked and proved in frontier form; `deepSix_of_IA_noIsolated`, `strictSeparation_three_of_isolated`. These stay valid as implications; their hypothesis `NoIsolatedDeep` is false in unrestricted form at width 4 if stated for all families (to be confirmed against the witness by the lead). Build 5959 jobs.

## Update 62 (2026-12-21)

Two-key lead: `Tests/IsolatedCheck.lean` (`deepFive4_no_frontier`, kernel `decide`; table-level refutation of `NoIsolatedDeep`, not yet a formal `not_noIsolatedDeep`). `TopBlock.lean` (no sorry; axioms of `blockSix2_of_topBlock2`, `blk_frontier_lost_untyped`, `topBlock2_of_split` printed by me: standard). Proved: the block tie of levels 0,1 leaves a sorter family; the four block outputs, block literals and block swap classes are dead; block frontier lemma (non-dead gate with dead gate input is lost and not block-typed); `topBlock2_of_split`, `topBlockSplit_of_ten_two`, `blockSix2_of_topBlock2` (no size hypothesis needed). Open Props: `TopBlock2` (every two-key sorter of width ≥ 3 loses ≥ 12 under the top block tie for some tie vector), `TopBlockSplit`, `TypedTenTwoFrontier`. Not proved: typed lost ≥ 10 (needs distinctness of outputs/readers across the two levels). Machine lead: on deepFive4 the bottom block of 2 loses 10–11 (so only "best/top block" can hold). Build 5961 jobs.

## Update 63 (2026-12-21 ~04:05 UTC)
- Merged `DeepLeak.lean` (ladder lead). Proved (lead reports standard axioms; not printed by me): `untyped_lost_of_leak`, `carrier_of_leakyDeep`, `deepSix_of_typedFive_leakyDeep`, `deepSix_of_typedFive_leak23`.
- New open Prop `Leak23`: every width >= 4 sorter leaks (dead gate feeding a live gate) at level 2 or 3. Holds on 5442 circuits (exe, not kernel-checked). Off the live block route (DeepSix itself is refuted without size limit; this is the "some deep level" form).
- `NoIsolatedDeep` refuted again at width 4 by lead's `m4_j2.json` (exe only).
- Data: no circuit isolates two levels in 1..w-2 ("NoDoubleIsolation", not formalised); mechanism observed: the prefix chain stops at an isolated level.
- Build: `Build completed successfully (5963 jobs)`.
- Started in-session adversary (branch lead/adversary) on the TopBlock2 split (typed >= 10, frontier >= 2).

## Update 64 (2026-12-21 ~04:55 UTC)
- Merged (in separate worktree; main checkout is held by the adversary subagent): `TopBlock3.lean`, `BlockMask.lean` (ladder lead), machine lead iso/attack data, two-key lead `TwoKeyBase9` reduction (finite checks not kernel-checked). Build: `Build completed successfully (5975 jobs)`.
- Axioms printed by me: `strictSeparation_three_of_topBlock23`, `blockSix3_of_topBlock3`: [propext, Classical.choice, Quot.sound].
- Live route restated: `TopBlock2 -> TopBlock3 -> forall W >= 1, StrictSeparation 3 W` (both unrestricted, no size hypothesis).
- Forced-mask attack on block of 2 (machine lead, width 4, r <= 80): floor 14; TopBlock2 unbroken. Width 5 and block of 3 not attacked yet. Not recomputed by me.
- CHANGED STATEMENT: the split `TypedTenTwoFrontier` (10 distinct typed + 2 untyped) is false on data as a fixed split: (typed, untyped) = (9,4), (8,5), (9,5), (8,6) occur; min sum 13. Old: typed >= 10 and untyped >= 2. New target: trade-off typed + untyped >= 12 (each typed coincidence charged to an extra untyped loss). The implication `topBlockSplit_of_ten_two` stays proved but its hypothesis is false on data.
- Also false on data: block superadditivity (242 top blocks at w=4); every-block / non-top-block forms (deepFive4 block (2,3) loses 10). Only the top block survives.
- New open mechanism Props: `HiddenTopMaskDep`, `HiddenTopMaskColl` (164/164 on data).
- Note: an earlier RUBRIC commit accidentally included the adversary subagent's in-progress files (`AdversaryMain.lean`, `Adversary.lean`); they build; final versions come with its branch.
- Fan-out: three in-session agents on TopBlock2 (frontier/trade-off, sequential ties, contradiction via masks), working outside the repo.

## Update 65 (2026-12-21 ~05:05 UTC)
- Merged `lead/adversary`: `TopBlockSplitRefute.lean`. Build: `Build completed successfully (5977 jobs)`.
- REFUTED IN LEAN (axioms printed by me, standard three): `not_topBlockSplit : ¬TopBlockSplit`, `not_typedTenTwoFrontier`. Witness `advC` (17 gates, width 3): typed 8, frontier 2 at every tie vector (loss 13 by table).
- Old: TopBlockSplit / TypedTenTwoFrontier (typed >= 10, frontier >= 2). New: none with fixed parts. Data (5389 circuits, exe): typed >= 8, untyped >= 2, total >= 13; typed + frontier can be 10; frontier can be 0 (advFront0, kernel-checked counts). Untyped lost gates are not all frontier gates (dead gates computed from dead gates only; at width 3 also lost gates with no dead input).
- `TopBlock2` itself unrefuted (min 13 everywhere). `topBlock2_of_split` remains a proved implication from a false hypothesis.

## Update 66 (2026-12-21 ~05:30 UTC)
- Merged two-key lead `BlockTradeoff.lean` (`TypedPlusUntyped`): contradicted by `adv_counts` (advC typed 8, frontier 2); lead asked to add `¬TypedPlusUntyped` and restate over all lost classes. Build 5979.
- Added `SortVsCheck/BlockSeq.lean` (from in-session sequential agent; integrated and built by me). Build: `Build completed successfully (5981 jobs)`. Axioms printed by me: standard three.
  - PROVED unconditional: `blk_loss_eight` (every top-block tie vector loses >= 8); `blk_comm` (block tie = two successive single ties, either order).
  - PROVED: `topBlock2_of_topSeq : TopSeq 4 → TopSeq 5 → TopSeq 6 → TopSeq 7 → TopBlock2`; `topBlock2_of_midSeq : NonTopFive → MidSeq 5 → MidSeq 6 → MidSeq 7 → TopBlock2`; `TopSeq K`, `MidSeq K` for K >= 8.
  - New OPEN Props: `TopSeq K` / `MidSeq K` (K = 4..7): first tie loses exactly K ⇒ some second tie brings block loss to 12. Data (5,435 circuits, exe, not kernel-checked; data/core/fan/): never violated; given first loss 5/6/7 at level 1 the second loses >= 9/8/6 (needed 7/6/5). loss1+loss2 >= 13 at EVERY tie vector.
  - This is the current valid split of TopBlock2 (replaces the refuted typed/frontier split).

## Update 67 (2026-12-21 ~05:45 UTC)
- Merged two-key lead `BlockTradeoffRefute.lean`: `not_typedPlusUntyped`, `lost_split`, `topBlock2_iff_dfr` (DeadFrontierRest equivalent to TopBlock2; no reduction). Build 5983. Axioms as reported by lead, not printed by me.
- In-session frontier agent finished: independent refutation of TopBlockSplit (witness newupper_3, 17 gates) — duplicate of `TopBlockSplitRefute`; NOT integrated into the build, files kept in data/core/fan/frontier/ (compiled by the agent only). Its `DeadBoundary12` candidate is false on data (w3_19 circuit: 11). Conclusion of that angle: no typed/dead/frontier split simpler than total loss is true; path argument forces only one boundary gate.
- Live split of TopBlock2: sequential cases `MidSeq 5/6/7` (BlockSeq.lean). Assigned: two-key lead on MidSeq 5; in-session agent on MidSeq 7, 6.

## Update 68 (2026-12-21 ~06:00 UTC)
- Added `SortVsCheck/BlockSeq2.lean` (in-session agent; integrated and built by me). Build: `Build completed successfully (5985 jobs)`. Axioms printed by me (standard three): `topBlock2_of_midSeq56 : NonTopFive → TopFiveAny → MidSeq 5 → MidSeq 6 → TopBlock2`, `topBlock2_of_topFive : TopFiveAny → TopSeq 5 → TopSeq 6 → TopBlock2`.
- New OPEN Prop `TopFiveAny`: every two-key sorter family of width >= 2 loses >= 5 at the top tie for some value (weaker than `TwoKeyThinMaskedOpen`). Data: min exactly 5 at widths 2, 3; >= 6 at widths 4-8. K = 7 and K = 4 cases eliminated given it.
- Agent's judgement (data only): hardest remaining case is K = 6 (margin 1, no rigid first-tie shape); K = 5 rigid with large margin but needs a mask theorem.
- Contra agent finished: `topBlock2_iff_overlapPaid` (inclusion-exclusion restatement, equivalent to TopBlock2; not integrated; archived in data/core/fan/contra/). No reduction.
- DEPENDENCY diagram redrawn.

## Update 69 (2026-12-21 ~06:25 UTC)
- Merged two-key lead `MidFive.lean` (`Hidden5Extra → MidSeq 5`; build 5987; content not reviewed by me).
- Added `SortVsCheck/BlockSeq3.lean` (in-session agent; integrated and built by me). Axioms printed by me: standard three.
  - `topBlock2_of_midSeqMax : NonTopFive → TopFiveAny → MidSeqMax 5 → MidSeqMax 6 → TopBlock2` (weaker hypotheses than MidSeq: the other level-1 value loses at most K).
  - `topFiveAny_of_adaptive : TwoKeyAM0OpenAdaptive → TopFiveAny`.
- Data (exe, not kernel-checked): `MidSeqMax 6` has no instance on 5,435 circuits (best level-1 loss is 5 or >= 7); the open case of `TopFiveAny` (thin masked top with <= 4 contraction-type deaths at both constants) has no instance on the corpus. Neither is proved.

## Update 70 (2026-12-21 ~07:00 UTC)
- ERROR BY ME: commit 1cfd078 (hand merge of lead/k2-column) was pushed to main with conflict markers in SortVsCheck.lean and a duplicate lakefile target; main did not build for a few minutes. Fixed in the next commit; sync2.sh now always builds before pushing.
- Merged `BlockSplitGen.lean` (ladder lead). Build: `Build completed successfully (5991 jobs)`. Axioms printed by me (standard three): `topBlock3_of_topSix : TwoKeyTopSix → TopBlock2 → TopBlock3`.
- So TopBlock3 is no longer a separate atom: it follows from TopBlock2 plus `TwoKeyTopSix` (top tie loses >= 6 at width >= 4; open). Also `strictSeparation_three_of_topSix_block22 : TwoKeyTopSix → BlockSix2At2 → ∀ W ≥ 1, StrictSeparation 3 W` (as reported by lead).
- Machine lead attacks (not recomputed by me): block of 2 at width 5 floor 14; block of 3 at width 4 floor 20.
- Ladder lead data: with dead gates counted, min (deadTyped + frontier) = 13 for block 2 at w >= 4, 20 for block 3; 11 at w = 3 (where BlockSix 2 is not needed).

## Update 71 (2026-12-21 ~07:30 UTC)
- Merged machine lead `TopFiveRefute.lean`, `CircTestLossC.lean` (hand merge; scan hit was a comment). Build: `Build completed successfully (5995 jobs)`.
- REFUTED IN LEAN (axioms printed by me, standard three): `CircTest.not_topFiveAny : ¬TopFiveAny`; also `not_twoKeyThinMaskedOpen`, `not_twoKeyAM0OpenAdaptive`. Witness `topFour3`: 21 gates, width 3, top tie loses exactly 4 at both values (top readers masked by a bottom input).
- CHANGED: route `topBlock2_of_midSeqMax` / `topBlock2_of_midSeq56` (hypothesis TopFiveAny) is dead as stated (true implications from a false hypothesis). Live block-2 route reverts to `topBlock2_of_midSeq : NonTopFive → MidSeq 5 → MidSeq 6 → MidSeq 7 → TopBlock2` (or `topBlock2_of_topSeq`). Old: TopFiveAny (some top tie loses >= 5, width >= 2). New: MidSeq 7 (level-1 tie loses exactly 7 ⇒ residual top tie loses >= 5 for some value; data min 6).
- AT RISK: `TwoKeyTopSix` (top tie >= 6 at width >= 4; data min 6, never attacked) — used by `topBlock3_of_topSix` and `strictSeparation_three_of_topSix_block22`. Machine lead asked to attack at widths 4, 5.
- Machine lead data: level-1 best loss exactly 6 does occur (4 circuits; residual top loss >= 8), correcting the in-session agent's "never"; annealing did not break MidSeqMax 5/6 (floors: residual 9 and 7).

## Update 72 (2026-12-21 ~07:50 UTC)
- Astra is back. Merged `AstraFourFive.lean`: `astraFourFive_tables` (kernel-checked): reduced width-4 two-key sorter, 215 gates, 210 classes remain at all eight single ties (loss exactly 5 everywhere, both top ties included). Build: `Build completed successfully (5997 jobs)`.
- This contradicts `TwoKeyTopSix` at table level (family transfer to `¬TwoKeyTopSix` pending, Astra). Therefore `topBlock3_of_topSix` and `strictSeparation_three_of_topSix_block22` rest on a (to be formally) refuted hypothesis. Old: TopBlock3 from TopBlock2 + TwoKeyTopSix. New: TopBlock3 open again; ladder lead asked for a trade-off reduction (top tie exactly K ⇒ residual block-2 >= 18 − K).
- Block statements unbroken on this circuit (computed by me, `lake exe blocklossall data/astra/four_five.json`): top block of 2 loses 202, top block of 3 loses 211.
- Pattern: every fixed single-tie bound above the proved ones (top >= 4, non-top >= 5 argued) has now been refuted without a size limit; only sums over adjacent top ties survive.

## Update 73 (2026-12-21 ~08:15 UTC)
- Merged ladder lead `TopBlock3Seq.lean` (hand merge, built before commit). Build: `Build completed successfully (5999 jobs)`. Axioms printed by me (standard three): `topBlock3_of_topSeq3 : TopBlock2 → TopSeq3 4 → TopSeq3 5 → TopBlock3`.
- Also proved (lead's report): `blk3_loss_twelve` (unconditional 12), `topBlock3_of_blkSeq3 : TopBlock2 → BlkSeq3 12 → BlkSeq3 13 → TopBlock3`.
- New OPEN Props `TopSeq3 K` (K = 4, 5): top tie loses exactly K ⇒ some (c1, c2) bring block-3 loss to 18. Lead's data (491 circuits, widths 4-8, before Astra's circuit): cases never occur there; astraFourFive has top loss 5, block-3 loss 211 (my run).
- Live route for three keys, every key length: NonTopFive, MidSeq 5/6/7 (⇒ TopBlock2), TopSeq3 4/5 (⇒ TopBlock3). No fixed single-tie bound above the proved ones is used any more.

## Update 74 (2026-12-21 ~08:45 UTC)
- Merged machine lead `TopSixRefute.lean`. Build: `Build completed successfully (6001 jobs)`. REFUTED IN LEAN (axioms printed by me, standard three): `CircTest.not_twoKeyTopSix : ¬TwoKeyTopSix`. Witness `topFive4`: 28 gates, width 4, top tie loses exactly 5 at both values. (Astra's 215-gate table said the same; this is the formal negation, with a small circuit.)
- Ladder lead marked theorems resting on TwoKeyTopSix / TopFiveAny; TopBlock3 trade-off holds on four_five (211) and padded topFour3 (30).
- Machine lead `OBJ=mid7` attack at width 4: residual top loss floor 6 (need <= 4 to break). MidSeq 7 unbroken.
- Started three in-session proof agents (k7, top45, mask) on the exact cases.

## Update 75 (2026-12-21 ~09:45 UTC) — THE UNRESTRICTED BLOCK ROUTE IS REFUTED
- Added `SortVsCheck/BlockTen.lean`, `BlockSmall.lean` (in-session agent k7) and `HiddenRefute.lean` (in-session agent top45), integrated and built by me. Build: `Build completed successfully (6009 jobs)`. Axioms printed by me (standard three): `CircTest.not_topBlock2 : ¬TopBlock2`, `CircTest.not_midSeq7`, `CircTest.Hid.not_topBlock3 : ¬TopBlock3`, `CircTest.Hid.strictSeparation_three_of_small`.
- REFUTED IN LEAN: `TopBlock2`, `TopBlock3`, `MidSeq 6`, `MidSeq 7`, `MidSeqMax 6/7`, `TopSeq 4`, `TopSeq 5`, `TopSeq3 4`, `TopSeq3 5`, plus `DeadFrontierRest`, `TopBlock2SplitD`, `TopBlock3SplitD`.
- Witnesses (hand-built, not search): `blockTen4` (36 gates, width 4; top loss 4, level-1 loss 6, every top-block-2 vector loses <= 10; I evaluated isSorter = true, length 36); `hid5` (55 gates, width 5; block-2 <= 10, block-3 <= 16 at all vectors). Mechanism: each hidden level uses its own mask taken from a BOTTOM-level input; masks never die under top ties; a block of h hidden levels loses 6h − 2, at about 15 gates per hidden level.
- Old: TopBlock2/TopBlock3 (unrestricted: some top-block tie vector loses >= 12 / 18). New: `TopBlock2Small`, `TopBlock3Small` (same with size hypothesis N + 5 <= 6·width) — open; `strictSeparation_three_of_small : TopBlock2Small → TopBlock3Small → ∀ W ≥ 1, StrictSeparation 3 W` proved. Why: hiding is possible at every level simultaneously, but only by spending ~15 gates per level.
- `BlockSix a` (with size hypothesis) is NOT refuted. But per `twoLB_of_topBlock2SmallAt`/`topBlock2SmallAt_of_twoLB` the size-restricted block step is equivalent to the induction step of the 6m−4 bound itself: no reduction remains.
- All earlier "attack floors" (14, 20) were local-search artefacts; hand construction beat them.
- Consequence: every tie-loss statement without a size hypothesis is now refuted. What remains is a statement about SMALL sorters only ("hiding is expensive": top tie loses <= 5 ⇒ many more than 6·width − 5 classes), which is untestable on data because no sorter that small is known.

## Update 76 (2026-12-21) — STOP
- User asked to stop. Leads and Astra told to push and stop; watcher, fallback trigger and the remaining in-session agent (mask) stopped. The mask agent was killed mid-run; whatever it left is in data/core/fan/mask/ (unreviewed, not in the build).
- Notes for resuming: `HANDOFF.md`.
- Last verified build on main at this point: see the line below.
- Build: `Build completed successfully (6009 jobs).`; sorry warnings: Statements.lean (3), Open.lean, TheLemma.lean (unchanged list not re-read this turn).
