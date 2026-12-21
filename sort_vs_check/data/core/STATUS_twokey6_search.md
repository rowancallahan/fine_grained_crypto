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

## Case analysis (2026-12-21; retarget to `TwoKeyPairTieCount` / DegSix)

Solver searches stopped (section above). Target: some pair j and value c with ≥ 6 `LocalDegen` gates under a_j = b_j = c. This section treats the **top pair, c = 0**; c = 1 is the same on the dual family.

Terms used below:
- **Reader:** a gate with a literal ±a_top or ±b_top as a direct input. Readers are `LocalDegen`.
- **Both-reader:** both inputs are top literals. It restricts to a constant, so each of its successors is `LocalDegen` too.
- **i0:** the first gate not symmetric in (a_top, b_top).

### Lean theorems (`SortVsCheck/TwoKeyCases.lean`; full `lake build`: "Build completed successfully (5857 jobs).")
All four depend on axioms [propext, Classical.choice, Quot.sound].

| case | hypotheses (case conditions, not conjectures) | proved count | theorem |
|---|---|---|---|
| every derivation | — | i0 is a reader, and all earlier gates are symmetric | `first_nonsym_reads` |
| A | a∧b and a∨b (any two distinct symmetric both-readers) computed directly | **3** (AND, OR, i0) | `caseA_three` |
| A1 | A, and i0 is itself a both-reader (a∧¬b or ¬a∧b) with a successor s | **4** | `caseA1_four` |
| A + successors | A, AND has a successor sa, OR has a successor so; sa, so, i0 distinct | **5** | `caseA_succ` |
| B | AND or OR is not a both-reader | **1** local (i0); the 3 of `top_three_degenerate` is `Degen`, not `LocalDegen` | — |

Lemmas proved along the way:
- `bothReader_const`: a both-reader restricts to a constant.
- `Succ.lt`: a successor comes later.
- `Succ.not_bothReader`: a both-reader reads no gate, so a successor is never AND or OR in case A.
- `localDegen_of_succ_both`: a successor of a both-reader is `LocalDegen`.

### Test calculations in Lean (`SortVsCheck/Tiny/DegCount.lean`)
- Computable D_j(c) and a case classifier `topCase`, on `Nat` truth tables, with all checks by `decide +kernel`.
- This is a test layer only; no proof imports it.

| circuit | case | top D (c = 0, 1) | max_c D per pair | theorem |
|---|---|---|---|---|
| repo SORT(2,2), 9 gates | B (OR direct, AND not) | 6, 6 | [6, 5] | `sort22_case`, `sort22_table` |
| repo SORT(2,3), 17 gates | B (neither direct; i0 = a∧¬b both-reader; AND = a⊕i0, OR = b⊕i0) | 6, 6 | [6, 7, 6] | `sort23_case`, `sort23_table` |
| width-2 optimal with top max_c D ≤ 5 (9 of 25 enumerated, `twokey6/top5.py w2 25`) | **all 9: A-thin** | 5, 4 or 4, 5 (one has 5, 5) | [5, 7] | `w2_thin_case` (circuit 0) |

### The case where only 5 is obtained: **A-thin**
The conditions, all from `topCase`:
- a∧b and a∨b are both-readers with **no successors**: they are sink outputs, so being constant cascades to nothing;
- i0 is a single reader, not a both-reader;
- the asymmetric information enters through exactly **two single readers**, one per top variable. In 8 of the 9 circuits one is XOR-type and one is AND-type; in the other, both are AND-type.

The count at the better c is then:
- AND and OR (2);
- the two single readers (2);
- the successor of the AND-type single reader at its controlling value (1).

That is **5**, and in all 9 width-2 circuits it is exactly 5. At the other value of c, the AND-type reader becomes a copy, giving 4. Those circuits reach 7 at the bottom pair.

So, for the top pair:
- in A-thin, 5 is the true value at width 2, so a top-pair-only proof cannot give 6 there;
- the proved count in A-thin is 3 (`caseA_three`);
- the gap to 5 is the two single readers and the one successor. They are forced semantically: dependence on each variable, and a reader controlling at some c. None of this is formalised.

### Width 3
- Resynthesis around the repo circuit (3 runs × 1100 s, `top5.py w3 1 1100 s`) found 58 circuits of 18 gates; **none** has top max_c D ≤ 5. The machine lead found 3 in 1066 at 18 gates and 1 in 715 at 19 (`STATUS_twokey6.md`); those circuits are not available here, so they are not classified.
- Both optimal repo circuits are in **case B**, so case A is not the typical case at the optimum.
  - In case B the local count rests on i0 being a both-reader: AND and OR are then XOR-readers of i0, so they become readers (kind 1) and successors (kind 2) at once.
  - That is not proved: case B has only `first_nonsym_reads`.

### Next steps for a 6
1. **Case B, i0 a both-reader.** Show that AND and OR are readers or successors of a constant gate. In both repo circuits they compute b⊕i0 and a⊕i0.
2. **A-thin at width ≥ 3.** Either show that a 6th top-pair gate is forced, or, as the width-2 data suggests, move to another pair (bottom: 7 in all 9 A-thin circuits).
3. **Forcing the two single readers in Lean.** Use a closure argument per variable: the functions not depending on b_top are closed under ops, so some gate reads b_top. This is the same pattern as `first_nonsym_reads`.

### Reorganised as (I) / (II), after Astra's interior counterexample (2026-12-21)

**Input from main.**
- `AstraInterior.lean`: a 36-gate width-3 sorter whose middle pair has only **4** `LocalDegen` gates on either tie, while the exact class loss is 11.
- Masking a pair's bits with parities of other levels hides the loss from any local count.
- So a `LocalDegen` count at a *fixed* pair is refuted. My counts are still valid lower bounds on the loss, since `LocalDegen` ⇒ `Degen` ⇒ drop by `degenerate_drop`.

**(I) Some reader of the tied pair is AND-type, or a both-reader, with a successor.** The count is readers plus successors of gates that became constant.
- **Proved in Lean** (top pair; the lemmas are stated for any j except `first_nonsym_reads`, which is top-specific):
  - every reader is local (`localDegen_of_reads`);
  - every both-reader is constant, and its successors are local (`bothReader_const`, `localDegen_of_succ_both`);
  - a successor is strictly later and never a both-reader (`Succ.lt`, `Succ.not_bothReader`);
  - so the counts 3 / 4 / 5 hold in cases A / A1 / A-with-successors.
- **Not yet in Lean:**
  - (a) An AND-type *single* reader at its controlling value is constant, so its successors are local. This needs a `ctrl`-value lemma: the same proof as `bothReader_const` with one literal input and op(c, ·) constant.
  - (b) Forcing enough readers and successors to reach 6. Each per-variable dependence argument (a closure like `first_nonsym_reads`) gives one reader per variable. Cone-minimality gives successors, but the Lean `Der` does not have it: it allows unused gates, which is the cone-reduction gap in RUBRIC update 13.
- **(I) is not closed.** The width-2 A-thin data shows readers plus constant successors can be exactly 5 at the top pair. So (I) needs the pair choice, and its count has to be shown at a pair chosen from the circuit.

**(II) Every single-bit reader of the pair is XOR-type, and there is no both-reader.** Under the tie each reader x ⊕ h becomes h|ρ ⊕ c, a merge rather than a constant, so there is no cascade.
- **What is known**, in class-loss terms, by the hand Lemma 1 in STATUS_atom.md (not in Lean): N(S) − N(S|tie) ≥ |R| + 2 ≥ 4. Here R is the set of readers, and the +2 counts the two outputs at position j.
- **Target for (II), stated as class loss, not `LocalDegen`.** For some pair j in case (II) and some c,
  **N(S) − N(S|a_j = b_j = c) ≥ 6**,
  i.e. at least **two classes beyond the readers and the two outputs** must vanish under the tie.
  - Astra's circuit shows these can come from non-local merges: total loss 11 against 4 local gates.
  - So the proof must count merged classes of the restricted family (`degenerate_drop` with `Degen`, or a direct N computation), not gates with collapsed inputs.
- In prose this is the two-key lead's MaskedTopReader / "mask cancellation costs two": the masks h must be removed before the mask-free outputs at other positions, and the claim is that this forces two classes to merge.

### Retarget to class loss (`TwoKeyPairSixFrom1`), after `AstraAllPairs.lean` (2026-12-21)

**Why.** Astra's 74-gate width-3 sorter has 5 `LocalDegen` gates at every pair and value, while the exact losses are 19–25. So the local statement `TwoKeyPairTieCount` is false. The case-I counts stay valid as lower bounds on class loss.

**New Lean** (`TwoKeyCases.lean`; axioms [propext, Classical.choice, Quot.sound]; `lake build SortVsCheck.TwoKeyCases` → "Build completed successfully (5514 jobs)"):
- `loss_of_local_add`: a set I of `LocalDegen` gates at pair j, plus one more gate m ∉ I that is `Degen` in any way (including a non-local merge), gives N(S) − N(S|a_j = b_j = 0) ≥ |I| + 1. Proof: `degenerate_drop` on insert m I.
- `caseA_succ_merge_six`: case A with successors (the five gates of `caseA_succ`, whose conclusion now names the set {ia, io, i0, sa, so}), plus one degenerate gate outside it, gives **top 0-tie loss ≥ 6**.
  - This is the "local 5 + one non-local merge" form of case I.

**Case I inside the MinCex frame.**
- In a minimal counterexample, every tie loses ≤ 5 (`cex_loss_le_five`).
- By `der_exact_loss`, the loss equals the number of gates that are trivial or merge with an earlier class (`lostGate`).
- So if case A with successors holds at the top, then by `caseA_succ_merge_six` **no gate outside {ia, io, i0, sa, so} is lost under the top 0-tie**: the lost set is exactly those five.
- That is the constraint a case-I proof must contradict. Find one more lost gate, for example a successor of the AND-type single reader at its controlling value (case (I)(a) above, not yet in Lean), or any merge.
- Whether such a gate must exist is exactly what is open.

**Case II inside the MinCex frame** (every single reader of the pair is XOR-type, no both-reader).
- Hand Lemma 1 (STATUS_atom.md, not in Lean): loss ≥ |R| + 2. With loss ≤ 5 this gives:
  **in a minimal counterexample every case-II pair has at most 3 reader classes, at both values of c.**
- The two outputs at that position and the ≤ 3 readers then account for all of the loss. **No other class may vanish under either tie of that pair**: no merges among masked classes, and no lower output becoming equal to an existing class.
- So case II must supply: for some case-II pair, a sixth lost class under one of the two ties. The masked readers give |R| ≤ 3, and the masks must be cancelled before the mask-free outputs at other positions, so the target is one extra merge where the mask meets itself.
  - Formal next step: put Lemma 1 in Lean, as `drop_set` on readers ∪ {min_j, max_j}. Then state `CaseIIMerge`: in case II some tie loses a class outside readers ∪ outputs.

## Width-3 seed `piece_seed14` by structure (2026-12-21; after `AstraFive.lean` refuted `TwoKeyPairSixFrom1`)

`SortVsCheck/TwoKeySeed14.lean` is root-imported. Both theorems depend on [propext, Classical.choice, Quot.sound]. Full `lake build` → "Build completed successfully (5901 jobs)".

| Lean name | status | content |
|---|---|---|
| `TwoKeyBase9` | **OPEN** (solver-exact: SORT(2,2) = 9 gates) | `SortFamBound 2 2 9`; proved value 8 (`sort22_N8`) |
| `PairFiveAt3` | **OPEN** | every width-3 sorter family with N ≤ 13 has a pair j and value c whose tie loses ≥ 5 |
| `seed14_of_base9` | proved | `TwoKeyBase9 → PairFiveAt3 → SortFamBound 2 3 14` |
| `seed14_frame` | proved | under `TwoKeyBase9`, a width-3 family with N ≤ 13 has **N = 13**, both top residuals have **exactly 9** classes (top loss exactly 4), and **every** tie loses ≤ 4 |

**How this splits the seed:**
- **Width 2:** `TwoKeyBase9`. The kernel route extends `Sort22c` from 8 to 9.
  - `Sort22c` restricts by the first non-symmetric variable, where a ≤ 7-class family has a ≤ 4-class rigid residual.
  - For 9 the same scheme must exclude 8-class families, whose residuals have ≤ 5 classes.
- **Width 3:** `PairFiveAt3`, needed only for families with N = 13 (by `seed14_frame`).
  - Such a family loses ≤ 4 at all six ties.
  - Its two top residuals are optimal (9-class) width-2 sorter families.
  - Its four other residuals have 9 to 11 classes.
  - The width-2 9-class families are few (33 nine-gate circuits in the machine lead's data; 25 enumerated here, `twokey6/top5.py w2 25`).
  - So the remaining step is: no 13-class width-3 family has *both* top residuals among the 9-class width-2 families *and* lose ≤ 4 at the middle and bottom ties.
- **Consistency:** Astra's 224-gate family loses exactly 5 at every tie, so it satisfies `PairFiveAt3`. No known family violates it. (It is a statement only about N ≤ 13, which no Astra family meets.)
- **Not done:** listing the 9-class width-2 families in Lean (they would be a finite list of `Finset`s, checked by kernel `decide` as in `Sort22b`), and the lifting argument from a top residual back to S. No width-3 enumeration is used or needed for the stated split.

## Review of PAIR_FIVE (2026-12-21; `data/astra/PAIR_FIVE.md` on main)

**Verdict: I found no fatal gap.** Every step checks out by hand; the minor imprecisions are listed below. It is **not formalised yet** (`interior_five` not written), so the claim stays unproved in Lean. The points the coordinator asked about:

| step | finding |
|---|---|
| "each gate depends essentially on both operands" | **Holds for `Theta.Der`.** If `op i` ignores one operand, `g i` is φ(U) with φ unary. Then `g i` is constant (`D.nt`), or `g i` = ±U. If U is trivial, `g i` is trivial (`D.nt`). If U = g l with l < i, then −g l is not normal (`D.z0`), so `g i = g l` and `D.inj` gives i = l < i. The same argument excludes U i = V i. Needs a short Lean lemma; not in `Der` as a field. |
| "a single reader taking both bits supplies one fixed binary function" | **Holds.** The pair enters only through literal inputs. A both-bit reader R is φ(a,b) for a fixed table φ, so on each slice (other inputs fixed) everything downstream is a function of φ(a,b). Outputs: the slices a and b cannot both factor through one Boolean φ (4 points into 2). Output ⊕ bit: the parity and a∧¬b slices separate 3 classes (`AstraSlice.two_slices`). |
| XOR-peeling: "equal surviving bases cancel globally" | **Holds**, given the budget assumption. With loss ≤ 4 on tie 0, the lost set is exactly {r1, r2, P, Q}. Every base (survivor or free literal) then has a restriction that is nontrivial and differs up to complement from every earlier nontrivial restriction (`lostGate` definition). So two bases with equal tie-0 restrictions are the same node, and P = base ⊕ p1 ⊕ base ⊕ p2 = p1 ⊕ p2, a function of the pair alone. This contradicts the projection slices. |
| dual for tie value 1 | **The argument is symmetric in c and never uses the dual**: every step is stated for the tie a_j = b_j = c. The formalisation should use `embIns (w+1) true j` for c = 1 (atomic coordinates: `embIns_atom`, so `der_exact_loss` applies). **Formal gap:** `PairFiveAt3` is phrased with `(S.image dual).image (precomp (embAt w j))`. Deriving it needs N((S.image dual).image (precomp (embAt w j))) = N(S.image (precomp (embIns (w+1) true j))). Not found on main; true (dual = complement ∘ input-negation, both N-preserving), but it has to be proved. |

**Minor imprecisions (not gaps):**
1. "No output can be a reader": the case where X reads the *same* bit x again is not mentioned. Its other operand would be P itself, impossible by order.
2. Both-bits case: "requires two constant rows". This is only literally true if C has different constants on the two ties. If the constants are equal, one row would have to be constant 0 and 1 at once: also a contradiction.
3. **"Interior" is stronger than needed.** Only higher bits are used: projection slices come from strictly ordered higher bits, AND/OR slices from tied ones. The argument therefore works at **every non-top pair, including the bottom**. At the top, P = a∧b and Q = a∨b have no projection slices, so the top is genuinely excluded.
4. P ⊕ Q = a_j ⊕ b_j: true because {min, max} = {a, b} as keys.

**Sanity check on Astra's circuits** (middle pair, CircTest `exactLoss`; scratch probe, not committed):

| circuit | gates | loss (c=0, c=1) | readers of the pair | outputs read the pair? | readers before P / Q |
|---|---|---|---|---|---|
| `astraFive` | 224 | (5, 5) | 4 | both | 2 / 3 |
| `astraExact` | 128 | (5, 5) | 4 | both | 2 / 3 |

Both sit exactly in the claim's first branch ("the earlier output reads x"). There the claim forces the losses r1, r2, X = P ⊕ x, P and Q: five, matching the observed 5. Neither circuit can test the other branches, which assume loss ≤ 4 and so are vacuous on them.

**Formalisation plan for `interior_five`** (not started):
- (i) `der_essential`: the essentiality lemma above.
- (ii) Slice lemmas over `BF (2*(w+2))`, from explicit assignments of the higher bits at a non-top j:
  - P and Q restricted to the 4 (a_j, b_j)-points give a, b, a∧b (resp. a∨b);
  - P ⊕ x gives parity and a∧¬b.
- (iii) "Pair enters only through readers": a closure lemma like `first_nonsym_reads`. The functions that factor through a given reader set on every slice are closed under gates.
- (iv) The budget case split, on `lostGate` and `der_exact_loss` with `embIns (w+1) c j`.
- (v) The dual bridge, to get `PairFiveAt3`.

Estimated several hundred lines; (iii) and (iv) are the bulk.

### Formalisation of PAIR_FIVE: who does what (2026-12-21)
- **Astra** (`SortVsCheck/AstraPrefix.lean`, on main): slice assignments `sample_sort` (j ≠ 0), `prefix_two` (two distinct prefix readers for every non-top output and masked output), `no_unary`, `der_essential`. These cover plan items (i), (ii) and part of (iii).
- **This lead** (in progress, not yet committed):
  - (iv) the budget case split;
  - (v) the dual bridge;
  - `nonTop_five` (width ≥ 2, any j ≠ 0);
  - `PairFiveAt3`;
  - `SortFamBound 2 m (5m − 2)` by bottom-tie induction from `sort22_N8`.

## 2026-12-21 — PairFive formalisation: state (reply to status request)

Build (after merging main): `lake build` → `Build completed successfully (5947 jobs).` No sorry / native_decide / bv_decide / axiom in `InteriorFive*.lean`.

**Exact open statement being proved** (`SortVsCheck/InteriorFiveSeed.lean`):
```lean
def NonTopFive : Prop :=
  ∀ (w : ℕ) (S : Finset (BF (2 * (w + 2)))), SL S →
    (∀ p, IsWire S (fun z => sort2 (w + 2) z p)) → ∀ j : Fin (w + 2), j ≠ 0 →
      N (S.image (precomp (embIns (w + 1) false j))) + 5 ≤ N S ∨
        N (S.image (precomp (embIns (w + 1) true j))) + 5 ≤ N S
```
It covers every non-top pair, **bottom included**, at every width ≥ 2. Status: **OPEN**.

**Proved (lead), axioms `[propext, Classical.choice, Quot.sound]` for each:**
| theorem | file | content |
|---|---|---|
| `N_dual_embIns`, `N_dual_embAt` | InteriorFiveDual | dual bridge (v): `N((S.image dual).image(precomp(embIns m false j))) = N(S.image(precomp(embIns m true j)))` |
| `pairFiveAt3_of_nonTopFive` | InteriorFiveSeed | `NonTopFive → PairFiveAt3` |
| `twoKey_five_m_of_nonTopFive` | InteriorFiveSeed | `NonTopFive → ∀ m ≥ 2, SortFamBound 2 m (5m−2)` (bottom-tie induction from `sort22_N8`) |
| `fiveNT_of_nonTopFive` | InteriorFiveBridge | `NonTopFive → FiveNT` (LostSets; needs bottom) |
| `s2_of_nonTopFive` | InteriorFiveBridge | `NonTopFive → S2` (SixthSplit; interior only) |

So the two-key lead can plug `NonTopFive` straight into `PairFiveAt3`, `FiveNT` and `S2`.

**Who did what toward `NonTopFive` itself:**
- Astra (main, proved): `sample_sort`, `prefix_two`, `no_unary`, `der_essential` (AstraPrefix); `two_slices`, `reader_parity`, `two_constant_results` (AstraSlice); `pairReaders_two` (PairReaders).
- Gaps still open (lead, in progress, nothing committed yet): the reader-closure step, the budget case split (iv) under "every tie loses ≤ 4", and assembling these into `nonTop_five`. The essentiality lemma (`der_essential`) and the slice lemmas are done (Astra). The dual bridge is done (lead).

**Piece A (typed five: 2 outputs, 2 readers, 1 swap when the loss is exactly 5).** The PAIR_FIVE argument does **not** give these types for free. It counts lost gates as prefix readers and output/masked-output gates, and the two kinds can overlap: in the middle-pair probes (astraFive 224, astraExact 128) both outputs were themselves readers, with 4 readers in total. Typing the five needs a separate step: show that in the exact-5 branch the fifth loss is a swap class. That step is not in the hand proof.

## 2026-12-21 — Stopped (managing session request)

Work stopped on request. Formalisation agent stopped; it left no uncommitted files.
**Unfinished (OPEN):** `NonTopFive` itself, i.e. reader closure, budget case split (iv), and the final assembly. Everything listed as proved in the previous section stands (last full build: 5947 jobs, success). Notes from main: TopBlock2/TopBlock3 and the exact-K cases are refuted (BlockTen.lean, HiddenRefute.lean); NonTopFive is not refuted.
