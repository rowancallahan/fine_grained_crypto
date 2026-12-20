# Recurring obstacles

The same few problems keep stopping different routes. This file names each one once, says in plain
words what it is, lists every place it has stopped us, and says what would get past it.

**Rule for everyone (leads, helpers, Astra):** when a route fails, check this list first. If it is
one of these, add one line under "Where it has stopped us" with the file that records the attempt.
If it is new, add a new numbered section. Do not write up the same obstacle again elsewhere.

## The crux

**One sentence.** We cannot limit how many necessary jobs a single gate does.

Every proved bound here works by charging each gate to one job (one input bit, one comparison, one
bit position). Every failed route fails at the moment a gate might be doing two jobs at once, and
we have no argument that it cannot.

**How the numbered obstacles are the same thing.**

| Obstacle | Its relation to the crux |
|---|---|
| O1 gate sharing | The crux stated directly: jobs cannot be added up. |
| O2 XOR masking | The smallest concrete instance: one gate g = t ⊕ P carries an input bit *and* other work. |
| O3 per-bit counting | The method that assumes one job per gate; it is correct but can only ever count one. |
| O4 holding is free | The intuition "store, then move" assumes the stored order is paid for again per bit: that is O1a. |
| O5 no comparisons inside | The intuition "three comparisons" assumes they are done separately: that is O1b. |
| O6 self-similar tight case | What a circuit looks like when the double-duty gate is used at every level. |

O7, O8 and O9 are practical limits (Lean effort, search size, explicit constants), not the crux.

**Sharper wording (three-key lead).** Our arguments only count functions that become trivial or
identical under a restriction. One gate can hold several necessary roles that become trivial only
jointly (XOR masks, reconvergent constants), so restriction counting is capped at the deaths that
are forced syntactically. Getting past the per-bit ceilings needs a global invariant (rank,
potential, or a certified finite fact) that charges a gate once per role it plays, not once per
restriction it dies under. Astra agrees O1 is central and O2 is the bottleneck here; O7 and O9 are
separate and would remain even with sharing resolved.

**Current smallest form (2026-12-15).** `MuxLowerOpen` is half proved
(`SortVsCheck/AstraMuxStep.lean`: +1 always, +2 when the last top is unmasked). Remaining case: the
last top bit is masked at zero and the double-zero residual has exactly B + 1 classes.

**Smallest open statement that is exactly the crux.** Three keys, two top bits fixed to zero: the
remaining circuit still needs 2 more classes than a sorter of keys one bit shorter
(`MuxLowerOpen`, stated in `ASTRA_CHANNEL.md`; its smallest case is `Four8`, true by search). In
words: the gate that merges the third key's top bit with the others cannot also be one of the
gates sorting the lower bits. Proving this at every width would be the first no-double-duty
theorem here, and the same idea is what the product bound needs at scale.

**Observed pattern (machine lead, `data/chain27/WIDTHS.md`).** After fixing A = C = 0, the two
remaining controls (y, B) add exactly **+7** over the 3-key sort of the lower bits: Five13 =
SORT(3,1) 6 + 7 (SAT). The width-4 case needed for (3,6) is the same statement one width up: R8 ≥
SORT(3,2) 14 + 7 = 21. Candidate lemma: "two controls whose zero restriction leaves a 3-key sort of
width w add ≥ 7 classes, for every w" (a form of `MuxLowerOpen`; unproved).

**Test for a new idea.** Before spending time on a route, ask: at which step does it need "these
two pieces of work use different gates"? If the answer is "nowhere", it will give at most a
constant per bit (O3). If the answer is a step with no proof, it is the crux again.

---

Sizes used below: checker ≈ 4·n·w gates, sorter proved ≈ 2·n·w + n (B2, all gates count).
Three keys: checker 8w − 5, sorter proved 7w − 1.

---

## Regroup map (2026-12-15): one obstacle, seen from eight directions

Every route tried stops at the same point: **we can force gates to exist, but cannot show they are extra work**, because a gate can serve two jobs at once (O1).

| Route | How far it got | Where it stopped |
|---|---|---|
| Finite cells by SAT | (3,4) in Lean; (3,5) given `Five13` (SAT only) | next cell out of reach; no finite number of cells covers all widths (O8) |
| One-bit step 7 → 8 | reduced to `AndTightImpossible`, `XorTightImpossible`; AND shape forced (`CoreAnd.lean`) | the AND partner is a whole-key comparison shared by every bit level |
| Second dependent class (L1) | proved on paper all widths, in Lean at low width two (`AstraL1.lean`) | the class survives at control 0; no loss |
| Width-growing count (L1WIDTH) | ≥ w dependent non-outputs; ≥ 4w classes in a tight zero sorter | a sorter already needs ≈ 7w; no contradiction |
| "One loss ⇒ wasteful survivors" | — | counterexample for every w ≥ 3 (`data/astra/ACTIVE.md`) |
| Minimum-family exchange | ≤ 3 MSB-private classes (`CoreReuse.lean`) | nothing forces 4 private classes |
| Multi-bit steps | arithmetic in `MultiStep.lean` | two levels give +3, not +4 |
| Jobs + overlap | cap needed < 16w, observed ≤ 8w (`JobCosts.lean`, `data/core/OVERLAP.md`) | job lower bounds: order 3w − 3, move 3(w − 1); needed ≈ 12w each |
| OpenAI argument made explicit | — | no content at fixed n; threshold ≥ 2^2^2^175 (`data/core/OAI_RECHECK.md`); stopped |
| Information flow / network coding | — | conjecture reported disproved Oct 2026 (`data/core/NETCODING_STATUS.md`); mixing can beat routing |

What is different about the pieces that worked: each uses a property specific to sorting (rank structure of top bits, tags making the permutation an output, minimality of the family). Candidate lemmas still standing, by evidence: WASTE (one loss ⇒ zero image not minimum; base case = `four8`); "a minimum sorter contains no comparison bit" (exact at three small sizes); per-level sharing ≤ 8 (all circuits examined).

## O1. Gate sharing (no way to add costs up)

**Plain words.** We can prove what one job costs alone. We cannot prove that doing several jobs
costs the sum, because one gate may serve several jobs.

**Forms.**
- a. Across bit positions: one bit-slice of routing has a known cost; w slices might share gates.
- b. Across comparisons: one comparison costs 4w − 3; three comparisons might share work.
- c. Across halves: two half-size sub-problems inside one circuit can overlap.
- d. Across two kinds of work: moving keys and working out where they go.

**Where it has stopped us.**
- The designated-key steering charge can vanish on both sides of the last key in all three tested two-sided examples. See `data/astra/STEERING.md`.
- Placement, three keys: slice cost ≥ 8 only ties the checker — `data/external/place/place3.md`.
- Placement recursion PLACE(n) ≥ 2·PLACE(n/2) + swap: fails at the swap term; overlap exists in a
  4-key Beneš network — `data/external/place/place_rec.md`.
- "Three comparisons" route: `NoShare3Open`, `WeakNoShareOpen` — `SortVsCheck/CompareProps.lean`,
  `SortVsCheck/WeakNoShare.lean`, `data/external/comparisons/COMPARE.md`.
- Product bound n·w·log₂ n: every version — `PlaceLogOpen` in `SortVsCheck/Place.lean`.
- Sum bound 2nw + c·n·log₂ n: moving and ranking cannot be added (form d) — two-key lead report
  2026-12-15, recorded in `ATTEMPTS.md`.
- Selector with shared address: `MuxSharedOpen` in `SortVsCheck/MuxBound.lean`.
- Position counting F_p (alive under rho_p, trivial under later rho_q): disjoint by construction but the strict version is empty beyond p=0 (routing slice shared across positions, 100% in measured circuits); lower bound per position needs a direct sum — `data/core/STATUS_multibit.md`.
- Cut bound stacked on NAND per-bit deaths: cut gates are the same gates the death count already counts (0 extra in 309/309) — `data/external/cut_stack.md`.
- Spread/clamp residual for long keys: residual is a small circuit (≤ 1.8·nw), so residual size cannot add a growing term — `data/external/longkey_5_8.md`.
- Two comparisons on a shared key {[a≤b],[b≤c]}: **RESOLVED against the proved CMP = 2w−1.** `twoCmpNoShare_zero` (`SortVsCheck/BranchBound.lean`) proves ≥ 4w − 2 by charging first branching vertices (Astra's SPLIT.md). The per-bit edge count failed because it charged input edges; the copy gate is itself the branching vertex. Still open: the same against CMP = 4w − 3 (`TwoCmpNoShareStrongOpen`).
- MSB-private reuse (at most 3 classes serve only the MSB outputs, `SortVsCheck/CoreReuse.lean`) gives no contradiction in the tight AND case: the forced partner h of the mask has a cone through every bit level and feeds all t'-dependent outputs, so no class is forced private to one level — `data/core/STATUS_and.md`.

**What would get past it.** A measure that charges a gate to one job only (a potential function or
weighted count), or a restriction that keeps one job costly while making the others free without
making the first one free too.

- k8 (2026-12-20): winner-slice counting (Astra's `twoTopZeroW_six_minus_one`) gives N(double-zero) >= L2(m)+2m-1, where L2 is the two-key bound. The +2 step at B ~ 8m needs L2 >= 6m-2, which is above a two-key sorter's size. The classes for the comparison on the zero slice are invisible on winner slices.

## O2. XOR masking (a gate that hides what it depends on)

**Plain words.** A gate can be g = t ⊕ P, where t is an input bit and P is other work. Fixing t does
not kill g, it only renames it. So "fix a bit, count what dies" under-counts.

**Where it has stopped us.**
- The opposite fixing loses at least w+1 classes but leaves only two keys to sort. The three-key bound B does not transfer. See `data/astra/TIGHT.md`.
- Astra double-zero restriction, `SortVsCheck/AstraMuxStep.lean:178`. The last top gives one extra class in general and two when unmasked. The masked case still needs a second class.
- Three keys, loss exactly 3: the whole open lemma — `IsolatedMaskSmall`,
  `SortVsCheck/Cell33ThinMaskS.lean`; history in `data/cell33/THINMASK.md`, `data/isomask/`.
- False statements it produced: `ThinMaskedOpen3`, `IsolatedMaskOpen`, `IsolatedMaskImpossible`,
  `IsolatedMaskXorOpen`, `ThinMaskedAdapt` (all false as first stated; counterexample by mux lift,
  `data/isomask_h3/`).
- Sum bound: ranking can be computed inside gates that also carry low bits and cancel later.
- NAND model coefficient 4: the missing fourth death per bit.
- Four8, all 474 optima: kills + (projection - 6) = 2 via a second reader or an XOR-masked helper alive at both t=0 and t=1 (g7 = g4 xor g6); no kill count sees the 8th class — `data/core/four8_mask.py`.
- Deciding-positions adversary (three keys): under the identification restriction b0 := a0 a masked reader b0 ⊕ ρ survives, so the dead count is unproved — `data/external/comparisons/adversary_pq.md`, referee `adversary_pq_referee.md`.
- Two keys with advice: `Place2LowerOpen` (4w − 2) needs a fourth class per bit pair; proved 3(w − 1) — `SortVsCheck/Place2.lean`.
- B2 comparator slope 3 (`CmpLowerOpen (3w−c)`): top bit read only through g = t⊕h; Paul's substitution kills 2 but leaves a non-comparator (y∧R ≤ T ≤ y∨R) — `data/compare/elim_notes.md` (machine lead).
- XOR-masked last top of the two-top-zero residual (`MuxXorOpen`, `SortVsCheck/AstraMuxXor.lean`; k2 lead). At w=0 an XOR mask costs N ≥ B+3 (SAT). At w ≥ 1: the substitution normal form, the hybrid restriction, the monotone outputs and t := 1 all fail to give the second class — `data/core/STATUS_xor.md`.

- AND-masked last top, nonliteral partner (`SortVsCheck/CoreAnd.lean`, `data/core/STATUS_and.md`): proved the mask must be live at t'=0 (g = c xor (not t' and (b xor h))) and h is a nontrivial class enabled on all rows where the key is strictly below another; no extra kill from h found (restricting a low column to make h a literal costs the induction step itself).

**What would get past it.** Count classes of functions rather than gates (done: `N`), plus an
argument about the second output bits that all pass through the single masked gate (not done).
- k8 (NAND inverter case, data/nand/inverter/, HYPMIN.md): abstract 4-member family {¬y, NAND(x,y), mo, NAND(x,¬y)} meets all per-bit hypotheses with drop 3; the 4th unit needs merges, which XOR-style wiring avoids. Isolated XOR mask g' = t' ⊕ h (Cell33ThinMaskS): sensitive to t' everywhere, so agreement arguments fail.

## O3. Per-bit counting tops out at a constant

**Plain words.** "Fix one input bit, count dead gates, repeat" gives a fixed number per bit. It can
never give a factor that grows with n.

**Where it has stopped us.**
- Sorter coefficient: 2 per bit general, 7 per bit at three keys; need 4 and 8.
- Any growing ratio: this method cannot produce log n at all.
- Nested restriction families (zero or identify bits < p) give F_p = the per-layer drop, i.e. this obstacle again; non-nested D1 only adds shared slices — `data/core/STATUS_multibit.md`.
- Bit slices: sorting n single bits costs only about n gates, so slices give linear bounds.
- Reweighting gates (inverters cheaper, classes up to negation) does not help: the provable per-bit drop is 1 + 2α against checker 4–5 per key-bit at every α — `data/external/weighted_mu.md`.
- Comparator width step 4 via the two-key sorter proof: 3 of its 4 kills per bit are charged to output wires; a 1-output comparator keeps only 2 — `data/compare/step_notes.md` (machine lead).

**What would get past it.** A method that is not one-bit-at-a-time: restrictions of many bits at
once with a structured residual (as in `SortVsCheck/PlaceMux.lean`), or a genuinely global argument.
- Multi-bit steps (`SortVsCheck/MultiStep.lean`, `data/core/STATUS_multibit.md`): a k-step needs g >= 8k exactly (net deficit must stay below the base margin 1). Zeroing the top two bits of two keys leaves a width-3 residual of exact minimum 9 = SORT(3,1) + 3 (SAT), not 6 + 4, so 4 fixings at 3 kills give 21 < 22; needs `TwoStepOpen` (= `WidthStep2 3 16`, via loss >= 13 and residual +3). Same crux as O1/O2.
- k8 (NAND per-bit key step): proved 3 atom deaths/bit (4 in the non-inverter case, PerBit4); data ≥ 5; Φ rank-loss lemma refuted at K=3 (PhiK2Small); RANKS4/RANKID: three rank outputs force drop ≥ 5 only up to K = 12–13 (search, not proof).

## O4. Holding information is free

**Plain words.** Arguments of the form "the circuit must remember n·log n bits of order, each key is
w bits, so n·w·log n" fail: wires carry information at no cost. Only computing costs gates.

**Where it has stopped us.**
- Width/information argument: gives n·log n only, no factor w — `data/external/logtrack/LOGTRACK.md`.
- Index-holding when w > log n: 101 of 102 sorters at w ≥ 3 determine the permutation with 3 wires.
- "Encode and decode an index per key": the index is computed once and reused for every bit.

**What would get past it.** Showing that *using* the order costs per bit moved (this is O1a).

## O5. The best sorters do not look like comparisons

**Plain words.** Optimal small sorters contain no wire that equals "key i < key j", and the signals a
comparison network would use are not forced to exist.

**Where it has stopped us.**
- "Sorter must do three comparisons": extracting the order costs 8w, more than the gap.
- Steering functions not forced — `data/external/steering/STEERING.md`.
- Optimal (3,1) sorters (all 12) and sampled (3,2) sorters contain no full comparison wire — `data/external/comparisons/exact31_32.md`.
- Restricted families (comparator networks etc.) overlap 60–90%, so bounds for them do not transfer.
- Sort-then-compare reduction costs 2nw − 1 and gives nothing.

**What would get past it.** Nothing known; treat comparison-based intuition as a guide to
constructions only, never as a proof step.

## O6. Self-similar tight cases (induction never gains)

**Plain words.** The one bad configuration loses exactly the minimum at every level and reproduces
itself one size down. An induction from a small base then never improves the per-bit number.

**Where it has stopped us.**
- Three keys: tower 27 → 20 → 13 → 6 of tight 7-losses — `data/cell33/PIN27.md`, `EXACT.md`.
- Width 5 and up: base 14 at width two gives 7W, one short at W = 5.
- Two-column amortised step: needs 16, have 15/14 in the bad case — `data/cell33/PAIRSTEP.md`.

**What would get past it.** A statement at every width, not just the base (`MuxLowerOpen`), or a
step strictly above the tie (9 per bit from some width on, which needs two lemmas: see
`ASTRA_CHANNEL.md`).
- k8 (PIN27.md): exact-size 3-key case is a tower of tight 7-peels 27 → 20 → 13 → 6; with base 14 the induction gives 7W, never 8W − 4; MuxLowerOpen (+2) or a 9-step (+ L9Small for the M ≤ 2 branch) is needed.

## O7. Finite checks that are true by search but hard to put in Lean

**Plain words.** A small fact is confirmed by several independent searches, but the project rule is
no `native_decide`, so it needs a real case analysis.

**Where it has stopped us.**
- `Four8` (four-input function needs 8 classes): RESOLVED — `theorem four8 : Four8`, `SortVsCheck/Chain27Four.lean` (verified enumerator + `decide +kernel`, standard axioms).
- CMP(3) = 9: by SAT only.
- Cell (4,3): sorter ≥ 26 proved, need 30, exact search too large.
- `Four8`: t := 0 kills only one class in some optimal solutions (`data/chain27/v1_8_solution.txt`), so "restrict top, use SORT(3,1) ≥ 6" gives only N ≥ 7 (machine lead).

**What would get past it.** Elimination proofs in the style of the `Tiny`/`Cell` files, or a checked
certificate; otherwise list the fact as open.
- k8: four-input bound (3 columns need 8 classes, 7 UNSAT) checked independently with our own CaDiCaL encoding (PIN27.md); Lean certificate still missing.

## O8. Search cannot reach the interesting sizes

**Plain words.** The first size where a lemma has real content is beyond exact search.

**Where it has stopped us.**
- Both size-11 five-input searches reached 500,000 conflicts without a decision. See `data/astra/muxsearch/README.md`.
- Three keys of 4 bits with 24–27 classes: best known family has 75.
- ROUTE(3) between 9 and 12; PLACE(3,2) ≥ 10 with 10 timing out; CMP(4) at 12 gates.
- No sorter with loss exactly 3 at small size found or excluded by search.
- (3,6) via the width-4 residual: needs R8 (8 inputs) ≥ 21 or R6 (6 inputs) ≥ 19; 21 gates on 8 inputs is beyond SAT (Five at 12 gates on 5 inputs took 3.8 CPU-h). R6 at 16 and 18 timed out (3000 s). Upper bounds: known circuits restricted give R8 ≤ 40, R6 ≤ 24; R8 ⊇ SORT(3,2) whose best known circuit is 27 — `data/chain27/WIDTHS.md` (machine lead).

**What would get past it.** Structure first (as Astra's exact-size reduction did), search second.
- k8: exact-model SAT (RANKID.md) finds no feasible family below K = 11–12, so drop ≤ 4 UNSAT is vacuous there; w = 2 whole-key and pair-of-keys searches stuck at n = 1 (HYPMIN_W2/PAIR); N = 27 at W = 4 far below best known 75.

## O9. Constants are not explicit

**Plain words.** A growing lower bound for sorting exists in the repository (ported), but its
constants cannot be written down, so it never tells us at which n the sorter overtakes the checker.

**Where it has stopped us.**
- `sorter_lower_proved` / `OAIExtMin/OAIExplicit.lean`: superlinear, non-effective.
- Rung 3 of the goal ladder asks for exact numbers.

**What would get past it.** An explicit version of that argument, or a different one.

---

## Which obstacle blocks which goal

| Goal | Blocked by |
|---|---|
| Three keys, width 4 | O7 (`Four8` in Lean) |
| Three keys, width 5 and up | O2, O6 |
| General n, constant gap (coefficient above 4) | O2, O3 |
| Sum bound 2nw + c·n·log₂ n, c > 2 | O1d, O2, O3 |
| Product bound n·w·log₂ n (growing ratio) | O1a, O1c, O4, O9 |
| Cheaper checker / exact comparison cost | O7, O8 |
