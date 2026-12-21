
## any-pair tie (2026-12-20)

`SortVsCheck/PairTie.lean`: tying ANY bit pair j (a_j = b_j = 0, or = 1 via the dual family) of a
two-key sorter of width w+2 leaves the width-(w+1) sorter on the remaining bits. Proved:
`val_insertNth_le`, `embAt` (insert 0 at position j in both keys; `embAt_zero : embAt w 0 = emb0 (w+1)`),
`embAt_atom` (so `sl_cmp` applies), `sort2_embAt`, `sort2_embAt_wires`.
`TwoKeyPairSixFrom1` (open Prop): for w >= 1 some j and some tie remove >= 6 classes.
`twoKeyPairSix_of_topSix` (j = 0) and `strictSeparation_three_of_pairSix`, no sorry/axiom beyond
propext, Classical.choice, Quot.sound. So the six-step adversary may choose j depending on the family.

## Tie-back to gate elimination: paper analysis of the sorter (2026-12-20, lead)

Status: worked out by hand; nothing here is formalised except where a Lean name is given. The literature mapping (Blum 1984; Demenkov–Kulikov 2011; Find–Golovnev–Hirsch–Kulikov 2016) is in a separate section, added once the source reading is done.

**The tie as a linear substitution.** The tie a_top = b_top = c is two substitutions:
- (A) b_top := a_top, the Demenkov–Kulikov kind x_j := x_i ⊕ 0;
- (B) a_top := c.

The lemma asks 6 classes for the two variables, i.e. 3 per eliminated variable, the same rate as Blum's 3n.

**What (A) kills, in every family:**
- `min_top = a∧b` and `max_top = a∨b` become the literal a_top. These are 2 classes, and they become trivial, not constant.
- Every gate that is a function of (a_top, b_top) alone and is zero on the diagonal becomes a constant and dies: `a⊕b`, `a∧¬b`, `¬a∧b`.
- After (A) no output depends on a_top: with equal tops the order is decided by the lower bits. So a_top is an *irrelevant* variable of the residual. Any gate still depending on it is masking that cancels before the outputs.

**What (B) kills.** Gates that still read a_top must cancel. The masking dichotomy gives at least 1 class, and this is where the proved count of 4 comes from. A masked pair `g1 = a⊕ρ`, `g2 = g1⊕a = ρ` loses only one class under (B), since g1 merges with ρ. That is the "masked" case of `TwoKeySixResidualOpen`.

**Typical circuit.** The top block is AND, OR, e = a⊕b, gt = a∧¬e, and the carry `s = gt ∨ (¬e ∧ s_low)`. The tie kills:
- AND and OR (2);
- e and gt (2, they become constants);
- the carry s, which merges with s_low (1);
- often one more mux-side gate.

That is 5–6, so the natural circuits do not refute 6. The lemma needs 6 for every family.

**First step where the Demenkov–Kulikov count fails.** In their template, a top gate G = op(x, y) is made constant by the substitution. Every successor of G then has a constant input and dies, which gives the 3rd gate per variable. In the sorter, the gates fed by both top bits that survive in every circuit are the outputs AND and OR. Under the tie they become a *literal*, not a constant. Their successors read a legitimate variable and need not die. The bonus "successors of a constantified gate die" is guaranteed only for diagonal-zero gates (e, gt). A family need not use those as top gates: the masking case of the step-4 proof, where `x⊕ρ` is the first non-symmetric gate, avoids them. That is exactly the residual: |K| = 3 or 4 classes in the top block, with the 5th and 6th kills needing a *merge* of two lower classes rather than a collapse.

**Anti-tie for contrast.** b_top := ¬a_top makes AND/OR constant, so their successors die, and it trivialises every output: the order is decided by a_top. It kills a lot, but the residual contains no sorter, so it cannot drive the induction. This is the sorter's version of the disperser property failing: the function degenerates under the substitution that kills well.

**What gate elimination has that our step lacked: the choice of variable.** Gate elimination picks the substitution from the circuit, for example the inputs of the topologically first gate. Our step always tied the top pair. Tying *any* pair a_j = b_j also self-reduces (section above, `PairTie.lean`), so the adversary may now choose j per family. The weaker open statement is `TwoKeyPairSixFrom1`, with `strictSeparation_three_of_pairSix` proved from it. It is implied by the top-pair lemma (`twoKeyPairSix_of_topSix`), so it is a strictly-no-stronger single atom.

**Proposal: replace `one_lemma : TwoKeyTopSixFrom1` by `one_lemma : TwoKeyPairSixFrom1`.**
- Kept: `piece_seed14` and three-key separation still follow from it, the seed via the pair version of the seed induction (`sortFamBound_two_of_seed_pair`).
- Lost: `piece_step` (top pair specifically) would no longer be derived.
- I have not made the switch in `TheLemma.lean`. It is the coordinator's call, because the machine lead's residual analysis is phrased for the top pair. Since top-six implies pair-six, their residual would still close the weaker lemma.

## Switch: one_lemma is now the any-pair statement (2026-12-20, lead)
- `TheLemma.lean` now has one sorry, `theorem one_lemma : TwoKeyPairSixFrom1`.
- **Derived from it:** `twoKey_six_minus_four` (m ≥ 2), `piece_seed14`, `strictSeparation_three_all`.
- **Explicit hypotheses only:** the top-pair `TwoKeyTopSixFrom1`, which implies `one_lemma` via `twoKeyPairSix_of_topSix`, and the stronger 6m − 2. `piece_step` is removed, since nothing used it.
- Full `lake build` → "Build completed successfully (5845 jobs)."
- **Axioms:** `#print axioms strictSeparation_three_all` → [propext, sorryAx, Classical.choice, Quot.sound], and the sorry is `one_lemma`'s. `strictSeparation_three_of_pairSix` → [propext, Classical.choice, Quot.sound].
- **Sorry warnings:** `Open.lean:17`, `Statements.lean:48, 58, 71`, `TheLemma.lean:26` (`one_lemma`).

## Choosing the pair from the circuit (2026-12-20, lead; hand analysis, not formalised)

**Setting.** Under a full tie a_j = b_j = c both variables of pair j become constants. Three effects:
- (i) The outputs at position j become the constant c, for every j. At the top, AND(c,c) = OR(c,c) = c; below, min_j = max_j = c whichever key is selected. That is 2 kills, the two output classes, at every position.
- (ii) Every gate that reads only a_j, b_j becomes a constant, **whatever its type**, AND-type or XOR-type. Fixing both variables is stronger than the Demenkov–Kulikov single substitution.
- (iii) Bonus: a gate h = op(G, r) with G turned constant becomes r|ρ, ¬r|ρ or a constant, so its class merges into an existing one. That is a kill, unless h was already counted.

All families below are taken cone-minimal (allowed by `kill_mono`), so every non-output gate has a successor.

**Choice A: the pair of the topologically first gate G = op(x, y)**, with x and y inputs.
- **A1. x, y are the same pair (a_j, b_j).** Tie j. G becomes constant by (ii).
  - j ≠ top: G is not an output, since outputs at j ≠ top depend on more bits. So G has a successor h, which merges by (iii).
  - Kills: min_j, max_j, G, h, i.e. 4, provided h is neither min_j nor max_j. h = op(G, r) can be an output only if r already carries the select. That subcase needs its own count.
  - j = top: G is AND or OR or a diagonal-zero gate. AND and OR may be sinks, so no bonus. This is the old top-pair difficulty.
- **A2. x, y come from different pairs, and G is AND-type** ((x⊕α)∧(y⊕β)⊕γ). Tie the pair containing x with c = α. G becomes constant, and its successor merges, the Demenkov–Kulikov bonus. Kills: the 2 outputs at that position, G, and its successor. That is 4, with the same distinctness caveat.
- **A3. x, y come from different pairs, and G is XOR-type** (x⊕y⊕γ). Fixing x turns G into the literal ±y, which is trivial, so G dies. Its successors read a variable and need not die. **This is the first failing step.**
  - Demenkov–Kulikov close this case with y := x ⊕ c across the two variables. Here that is a substitution across *different* pairs, so it does not leave a sorter.
  - The same masking obstruction as O2 reappears: XOR gates across pairs as first gates.

**Kills still needed after A1 or A2.** Each gives about 4 guaranteed kills. Two more must come from the comparison chain: the select s, which depends on pair j, merges with the select of the remaining bits. This is the same merge that the top-pair residual needs, so choosing j by the first gate moves the difficulty to the merge but does not remove it.

**Choice B: the lowest pair.**
- Every output at positions above j depends on the low pair through the select s, so the low pair has no special independence. Its only special feature is that the select depends on it weakly: it matters only when all higher bits tie.
- After the tie, the low comparison stage, i.e. gates whose only bit-j-related role is the last carry, should collapse. But a circuit may compute the carry from the top down, in which case the low pair enters last and the stage can be a single merge.
- No general count beyond (i) + (ii) was found.

**Choice C: a middle pair.** The machine lead's data says the middle tie kills exactly 7 in all 1915 optimal 3-bit families. I have not checked this data. It is untrusted until I have reproduced it.
- If it holds, then at width 3 the middle pair has slack 1 over the required 6. A middle pair sits between the two places where the select's dependence on it is structurally forced, from above and from below.
- A natural sub-atom: **`TwoKeyMidSixFrom1`**, the same as `TwoKeyPairSixFrom1` with j fixed to a middle index. It implies `one_lemma` directly, since j is chosen. It is not stated in Lean, because for even widths "middle" needs a convention, and the evidence exists only at width 3 for optimal (not all) families.

**Which choice gives the Demenkov–Kulikov bonus in every family?** None, in general.
- By choice A, some pair has a both-fed gate that becomes constant, unless every topologically first gate is XOR-type across pairs (A3).
- In A3 every tie turns the first gates into literals.
- The precise remaining atom for the "first gate" strategy: families whose topologically first gates are all of the form x⊕y with x and y in different pairs. For these the tie gives (i) plus literal collapses only, and the 6 must come from merges.

## The XOR-reader case (2026-12-20, lead; hand analysis, not formalised)

**Setting.**
- Fix a pair j, interior or not.
- A *reader* of a variable x is a gate with x as a direct input.
- **XOR case:** every reader of a_j and of b_j is XOR-type, and no gate reads both a_j and b_j. A gate reading both would be a function of the pair alone, so it would become constant under the full tie and give a cascade.
- R = set of classes of readers.
- The full tie is a_j = b_j = c.

**Lemma 1 (proved by hand). kill ≥ |R| + 2.**
- *Readers die.* A reader g = x ⊕ h, with x ∈ {a_j, b_j}, becomes h|ρ ⊕ c. Its class merges with the image of its own input h, or becomes trivial if h is a literal. Reader classes are distinct from their inputs' classes, because g ⊕ h = x.
- *Outputs die.* The outputs min_j and max_j become the constant c.
- *They are not readers.* On the sub-cube where every higher pair is tied and the lower bits of a and b are equal, min_j = a_j∧b_j and max_j = a_j∨b_j. So min_j ⊕ a_j = a_j∧¬b_j still depends on a_j. An output at j is therefore never an XOR reader of a_j (likewise b_j).
- *Counting.* Each class of R ∪ {min_j, max_j} becomes trivial or merges with an earlier class, namely an input of the gate. The merge graph is acyclic, so the chains end outside the set or at a trivial function. This is the `drop_set` pattern in `TwoKey.lean`. Hence kill ≥ |R ∪ O| = |R| + 2.

**In the XOR case |R| ≥ 2, so kill ≥ 4. That is no better than the proved `step4`.** The readers bound cannot do better, by this example:
- **The masked pair input.** Read b_j once as k = b_j ⊕ m and a_j once as g = a_j ⊕ k = a_j ⊕ b_j ⊕ m, where m is a function of the other bits.
- **It suffices for the outputs.** For fixed other bits, (g, k) is an invertible affine image of (a_j, b_j). For example a∧b = b ∧ ¬(a⊕b) = (k⊕m) ∧ ¬(g⊕m). So every pair-dependent output can be computed from g and k alone.
- **Under the tie** g becomes m and k becomes m⊕c: 2 reader kills. With the outputs that is 4, and nothing in the readers argument forces more.

**Where kills 5 and 6 must come from in the XOR case.** Every pair-dependent function now enters only through the masked signals g, k. To produce the pair's non-affine behaviour (min_j = a∧b on the tied sub-cube), some AND-type gate G must receive two inputs that each depend on the pair. On the sub-cube they are affine in (a_j, b_j): two distinct forms among a, b, a⊕b, each plus a mask.
- Under the tie, G's inputs become mask functions of the other bits. G survives as a gate on the masks, so it is not forced degenerate.
- What *is* forced is that the residual must still compute the width-(w+1) sorter. The masks m must be cancelled before the outputs at other positions, which are mask-free.
- So the remaining count is the masking obstruction O2 again: one class per cancellation, as in `Mask.masking_dichotomy`, and only 1 is proved.

**Named open statement (prose form; a Lean form needs reader/wiring data that `SL` families do not carry, so it is stated on circuits):**
> **XorPairSix.** Let C be a cone-minimal B2 circuit computing the width-(w+2) two-key sorter, w ≥ 1, and let j be a pair whose readers are all XOR-type with no gate reading both bits. Then the full tie at j, for some c, removes at least 6 classes.

Together with the AND-reader case this is `one_lemma` for that j. The AND-reader case is easier: the analogue with a reader that becomes *constant* gives a cascade, as in the machine lead's data.

**Is the XOR case easier?** **No, it is harder.**
- In the XOR case the guaranteed count is 2 (outputs) + |R| ≥ 4, with no cascade, since an XOR with a constant input is a copy, not a constant.
- In the AND case, choosing c at the controlling value of an AND-type reader makes it constant. Then its successors degenerate as well, so the same accounting gives at least 2 + 1 (the reader) + 1 (its successor) + 1 (a reader of the other bit) = 5, modulo the distinctness caveat that the successor is not an output.
- This matches the machine lead's observations: the cascade comes almost entirely from successors of gates that became constant, and "tie the pair of the first gate" fails exactly when the first gates are XORs (5 kills in 29 families).

**The atom, isolated further.** In the XOR case all the pair's information passes through masked affine signals. The 5th and 6th kills must come from cancelling those masks, a merge, not a collapse. So the smallest open piece is:
> **Mask cancellation costs two.** In a sorter circuit where pair j enters only through masked XOR readers, the masks are cancelled in at least two distinct classes that merge under the tie.

This is the same O2 (XOR masking) obstruction already logged in OBSTACLES.md, now localised to one bit pair.

## Testing the atom on the smallest model, and an amortised potential (2026-12-20, lead; hand analysis)

### (2) The tiny model: the atom is false as stated
**Model.**
- Inputs a, b, z; mask m = z.
- a and b are read only by k = b ⊕ z and g = a ⊕ k = a ⊕ b ⊕ z.
- Required outputs: min = a∧b, max = a∨b and F = z.

**Exact class count, by hand; no search needed:**
- **Lower bound.** k, g, min and max are forced members and pairwise distinct non-trivial classes, so N ≥ 4.
- **Upper bound.** {k, g, u = k⊕z, v = g⊕k, u∧v, u∨v} computes everything. Here u = b and v = a are *literals*, so they are trivial and N does not count them. So N = 4.
- **Under the tie a = b = c:**
  - k and g become z⊕c and z, both trivial;
  - min and max become c.
  - So kill = 4 = 2 readers + 2 outputs. There are **no extra merging classes**: the mask is cancelled by gates that compute literals, which cost gates but no classes.
- **With a non-trivial mask** (m = z1∧z2, F = m): N = 5 and kill = 4 again. k and g merge into m, and the outputs become constant. The unmasking gates are again literals.
- **Verdict.** "Mask cancellation costs two classes" is **false** for the bare function. Cancelling a mask back to a literal is free in N. Any proof needs the sorter's extra structure. In a sorter the readers' other inputs and the unmasked signals feed the comparison chain of the *other* bits, so the masked signals cannot simply be undone to literals at no cost. That is what has to be used.

**Consequence for N.**
- Compare with the unmasked circuit {a∧b, a∨b}: N = 2, kill 2.
- The masked circuit has N larger by 2 (the readers), or by 3 if m exists only as a mask, and its kill is larger by exactly 2.
- So masking does not lower the kill *relative to N*. It adds the same amount to both. This is the case for amortising rather than demanding 6 per step.

### (1) Amortised potential
- **Definitions.** Call pair j **masked** in a circuit if every reader of a_j, b_j is XOR-type and no gate reads both (the XOR case). Let M(S) be the number of masked pairs, and Ψ(S) = N(S) − 2·M(S).
- **Claim needed (one inequality per step):** for every cone-minimal sorter circuit S of width ≥ 3 there is a pair j and a tie with
  `kill_j(S) ≥ 6 + 2·(M(S|j) − M(S))`,
  i.e. Ψ drops by at least 6.
- **Base:** Ψ ≥ 8 at width 2, i.e. N ≥ 8 + 2·M for 2-bit sorter circuits.
- **Conclusion:** then N ≥ Ψ ≥ 8 + 6(m−2) = 6m − 4, which is all `one_lemma` is used for.
- **What the inequality asks in each case:**
  - **Masked pair j tied, other pairs' status unchanged:** M drops by 1, so the requirement is kill ≥ 4. This is **already given** by Lemma 1 (kill ≥ |R| + 2 with |R| ≥ 2). The XOR case is absorbed.
  - **Unmasked pair j tied, statuses unchanged:** kill ≥ 6 is needed. This is the AND-reader (cascade) case, where the hand count gives about 5 and the machine data shows 6–7.
  - **A tie must not create masked pairs**, or each created one must be paid for with 2 extra kills.
- **Remaining open pieces under this potential:**
  - (P1) the AND-reader tie kills ≥ 6;
  - (P2) ties never increase M, or pay for it;
  - (P3) the width-2 base N ≥ 8 + 2M.
  - (P3) is a finite statement about 4-input circuits up to cone-minimality. The proved 8 covers M = 0.
- **Why this is not formalised.** The potential needs wiring (which gates read a_j). `SL` families in the Lean development are sets of functions without wiring, so a Lean statement needs a circuit-level layer first.

**Recommendation:** pursue (1). The tiny model shows the per-step atom is false for the bare function, and that masking adds to N and to the kill in equal amounts. Amortisation converts the XOR case into a solved case (kill ≥ 4 suffices) and leaves the cascade case (P1), which the data supports.

## Correction to the amortised section, and the measure that works (2026-12-20, lead)

**Sign error in my previous section.** With Ψ = N − 2M, the requirement "Ψ drops by ≥ 6" for tying a masked pair j is
kill − 2 ≥ 6, i.e. **kill ≥ 8**, not ≥ 4. So the potential N − 2M does not absorb the XOR case. It *raises* the bar for masked pairs.
- This matches the tiny model: masking adds 2 to N and 2 to the kill.
- A potential N + C with credit C ≥ 0 does not help either: the final bound becomes N ≥ 6m − 4 − C.
- **Conclusion:** amortising by pair type does not lower what one tie must deliver. Withdrawn. P1, P2 and P3 as stated there are void.

**The coordinator's objection also holds.** In all 1915 optimal width-3 families AND(a0,b0) and OR(a0,b0) read the top pair directly, so M = 0 and the hard families are not "masked" at all.

### The fragment, counted exactly
Fragment: g0 = AND(a0,b0), g8 = OR(a0,b0), g6 = a0⊕g4, g7 = b0⊕g4, g9 = AND(g6,g7), g10 = b0⊕g9, with g4 independent of the top pair. Under a0 = b0 = c:
- **Constant input (readers of the tied variables):**
  - g0 and g8 become c;
  - g6 and g7 become g4⊕c;
  - g10 becomes c⊕g9|ρ = g4.
  - That is 5 gates.
- **Equal inputs:** g9 = AND(g6, g7) becomes AND(g4⊕c, g4⊕c) = g4⊕c. That is 1 gate.
- In total 6 gates become *locally degenerate*: one input is constant, or the two inputs become equal or complementary. Each merges into an earlier class or becomes trivial. So kill ≥ 6 by the `drop_set` pattern (acyclic merges), with no cascade argument needed.

### Measure
For a circuit C, a pair j and a tie value c, let **D_j(c)** be the number of gates g of C such that after a_j = b_j = c:
- one input of g is a constant (this covers every direct reader of a_j or b_j), or
- the two inputs of g compute equal or complementary functions of the remaining inputs.

**Lemma D (provable by the `drop_set` pattern).** If the gates of C compute pairwise distinct classes (true in cone-minimal optimal circuits), then kill_j(c) ≥ D_j(c). Each such gate becomes trivial or equal, up to complement, to its other input or to its twin input, which is earlier, so the merges are acyclic.

This includes everything provable so far:
- readers (Lemma 1);
- constant successors (the cascade): a successor of a gate that became constant has a constant input;
- twin consumers like g9.

**The atom, restated syntactically:**
> **DegSix.** Every cone-minimal B2 circuit computing the two-key sorter of width ≥ 3, with gates in distinct classes, has a pair j and a value c with D_j(c) ≥ 6.

DegSix together with Lemma D implies `one_lemma` for such circuits, and the per-step inequality is just D_j(c) ≥ 6. There is no potential, no base condition and no P2. (`one_lemma` is about all families. `kill_mono` and the cone reduction take it to cone-minimal ones, but distinct classes needs the circuit to be the family's own gate list. That bridge is not formalised.)

**Exact test for the machine lead, on the 1915 families:** for each j ∈ {0, 1, 2} and c ∈ {0, 1}, compute the restricted truth table of every gate under a_j = b_j = c. Count the gates whose input is a constant, or whose two inputs are equal or complementary. Report min over families of max over (j, c) of D_j(c), and for each j the distribution of max_c D_j(c).
- **Prediction from the data so far:** top 6 (5 + twin in the 134 hard families), middle 7, bottom 5 or 6.
- **Where DegSix could fail:** a family in which every (j, c) has D ≤ 5 while kill ≥ 6. That would mean the 6th kill is a non-local merge, i.e. a gate becomes equal to a non-input earlier gate. That case is then the true atom.

## Literature: gate elimination and the XOR-reader obstacle (2026-12-20, lead)

**Caveat.** The paper tools needed permission that nobody could grant, so I read no source in this session. Everything below is **from memory, unverified**. Treat each attribution as a pointer to check, not a citation.

- **N. Blum, "A Boolean function requiring 3n network size", TCS 28 (1984).** *(memory, unverified)*
  - Bound: about 3n for an explicit function built from an address and selection structure on top of parity-like parts, in B2, by gate elimination with constant substitutions.
  - Step: pick a variable at a topologically first gate and show 3 gates die. When the natural variable feeds only XOR-type gates, so that a constant creates no cascade, the proof uses the function's property to substitute a *different* variable or a pair. Roughly: the function keeps depending on suitable pairs after any few substitutions.
  - **Same obstacle, resolved by choosing the variable.** That freedom is what `PairTie.lean` now gives us, but only within same-pair ties.
- **E. Demenkov, A. Kulikov, "An elementary proof of a 3n − o(n) lower bound on the circuit complexity of affine dispersers", MFCS 2011.** *(memory, unverified)*
  - Function: an affine disperser, i.e. non-constant on every affine subspace of large enough dimension.
  - Substitutions: **affine**. If a gate computes an affine function, it can be set to a constant by an affine substitution. That kills the gate and every successor, because the successors get a constant input.
  - An XOR-type top gate x ⊕ y is handled by x := y ⊕ c. In general, the affine function computed by an XOR-chain gate is substituted.
  - **Same obstacle, resolved by affine substitutions.** These preserve the function class: an affine disperser restricted to an affine subspace is still a disperser of slightly smaller dimension.
- **M. Find, A. Golovnev, E. Hirsch, A. Kulikov, "A better-than-3n lower bound for the circuit complexity of an explicit function", FOCS 2016.** *(memory, unverified)*
  - Bound: (3 + 1/86)n for dispersers for quadratic varieties.
  - Method: a weighted measure (gates plus weighted variables) and quadratic substitutions. Cyclic circuits serve as an intermediate object, so substitutions can be made without breaking the induction.
  - **Same obstacle.** The degenerate XOR configurations that stop the affine argument at 3n are handled by quadratic substitutions, again preserved by the function class.

**What this means for us.** All three meet "a substituted variable feeds only XOR-type gates, so there is no cascade". All three resolve it with a substitution chosen from the circuit that **stays inside the function class**: a different variable, an affine form, a quadratic form. For the sorter, the only substitutions known to stay inside the class are same-pair ties (any j). A cross-pair substitution such as y := x ⊕ c makes a gate x ⊕ y constant but does not leave a sorter. So the precise gap is that **the sorter class is not closed under affine substitutions**.

Two ways out, both open:
- **(a) Enlarge the class.** Use a class of functions that contains the sorter and is closed under the substitutions needed, for example "contains a sorter of width w − 1 after a restriction of bounded size". Then show the class still has the 6-per-pair property.
- **(b) Use the sorter's semantics.** Show that an XOR-only reader structure forces extra degenerate gates (next section).

## Semantic argument for the 5th and 6th gate (2026-12-20, lead; hand analysis)

**Which pair, and why the top one.** Only the top pair has *routing*. Fix t := 0, where t is the top variable read by the first non-symmetric gate (as in `step4_split`); call the other top variable t'. Then in U = S|_{t=0}:
- **t' = 1:** the order is decided at the top, so every low output becomes a literal: min_i = a_i and max_i = b_i, or the swap.
- **t' = 0:** the tie case; the low outputs form the sorter of the remaining bits.

So all 2(m−1) low outputs are muxes selected by t'. The bottom pair has no lower outputs to route, and a middle pair routes only the outputs below it, and only when the pairs above tie. So the top pair gives the strongest semantic leverage, and the proved 3 (AND, OR, first non-symmetric gate g) already uses it.

**Count.** Let R' be the set of classes in U that read t' directly. Every such gate gets a constant input under t' := 0 and collapses. So
`kill_top ≥ 3 + |R'|` (by `step4_split` and the `drop_set` pattern; this is the proved 4 when |R'| ≥ 1).
- **|R'| ≥ 3:** kill ≥ 6. Done.
- **A reader r ∈ R' is AND-type with controlling value 0 at t'** (tie value 0; use the dual family for 1): r becomes constant, and every successor of r gets a constant input and collapses. Since r is not an output, it has a successor s ∉ R' ∪ {AND, OR, g}. Then kill ≥ 3 + |R'| + 1, so 5 at |R'| = 1. The *distinctness* of s from the already-counted gates is the caveat. s could be g only if g reads r, but g precedes every gate of U that depends on t' only when g does not depend on t'. This needs checking case by case.
- **|R'| = 1 and the reader is XOR-type**, r = t' ⊕ h: kill ≥ 4 only. Semantically this case is *always possible*. For any F(t', rest), put Φ(u, rest) := F(u ⊕ h(rest), rest). Then F = Φ(t' ⊕ h, rest), so the low outputs can be computed from r alone. The circuit for Φ must then undo the mask h inside every low mux. But undoing a mask can be free in N: the tiny model shows unmasking gates may compute literals.

**First sub-claim I cannot prove** (stated on circuits, since `SL` families carry no wiring):
> **MaskedTopReader.** In a cone-minimal sorter circuit of width ≥ 3, with t, U and t' as above, if t' has exactly one reader in U and it is XOR-type, r = t' ⊕ h, then at least two further gates of U become degenerate under t' := 0, i.e. get a constant input or equal or complementary inputs.

The semantic reason to believe it:
- When t' = 1 every low output is a literal, so each of the 2(m−1) low muxes must turn r back into "t' = 1 ⇒ pass a_i or b_i".
- After the tie, the gates that do this have an input that has become h. They degenerate exactly when h meets h again, the twin pattern of the 134-family fragment.

What is missing is a proof that two distinct such meetings are forced, rather than one shared one.

**Lean.** Nothing new formalised in this round. Both the reader count and MaskedTopReader need gate wiring, and the Lean families (`SL`, `N`) do not carry it. The next Lean step would be a circuit-level layer: a gate list with inputs, its family, and "reader of x" or "locally degenerate under ρ", with Lemma D (`kill ≥ D`) as its first theorem. That is a substantial addition, so I am flagging it rather than starting it unasked.

## Shear class (a) and the two-branch count (b) for the single XOR reader (2026-12-20, lead; hand analysis)

**Setting.** As in MaskedTopReader: U = S|_{t=0}, and t' has a single direct reader r = t' ⊕ h in U.

**Note on "reader".** `LocalDegen` in `TwoKeyReaderCount.lean` already counts *functional* readers: a gate whose input *computes* ±a_j or ±b_j. So a gate that recomputes the literal, e = r ⊕ h = t', makes all of e's consumers degenerate under the tie (`degen_of_lit_input`). Hence MaskedTopReader reduces to circuits that **never recompute ±t'** below r. That is a real reduction:
- If the circuit unmasks once to the literal, every consumer of that literal is degenerate. With two consumers, kill ≥ 3 + 1 + 2 = 6.
- It also explains the tiny model: there the unmasked literals u = b and v = a are exactly such recomputed literals. In a sorter of width ≥ 3 their consumers are the low-output gates, which do count.

**(a) Shear class: where it leaks.**
- Treat r as the input u. The rest of U computes Φ(u, rest) = F(u ⊕ h(rest), rest).
- The substitution u := c is t' := h ⊕ c. It makes r constant, so all of r's consumers degenerate: the Demenkov–Kulikov cascade.
- The residual is Φ(c, ·): for rest with h(rest) = c it is the low sorter; for rest with h(rest) ≠ c it is the literal routing. So it equals the width-(m−1) sorter only on the set {h = c}.
- **The leak.** To continue the induction we need a subcube inside {h = c} of bounded codimension, i.e. a short certificate for h = c. Nothing forces h to have one. h is an arbitrary earlier gate function. If h is, say, the parity of several low bits, then {h = c} contains no subcube of small codimension in those bits.
- So "contains a width-(m−1) sorter on a subcube after a bounded restriction" is **not** closed under the shear substitution. A counting induction through it needs a separate bound on the certificate size of the masks, and I have no such bound.
- Verdict: the class as proposed does not give 6 per pair. The step that fails is closure under u := c when h has no short certificate.

**(b) Two-branch count.**
- **What t' = 1 says.** Under t = 0, t' = 1 every low output is a literal. For each low position i and each output, write Φ_i(u, rest). Then Φ_i(¬h, rest) = a_i (or b_i) and Φ_i(h, rest) = sort_i(rest).
- **Meetings are forced.** On the points where a_i ≠ sort_i(rest), Φ_i(u, ·) = [u = h] ? sort_i : a_i. So Φ_i depends on u ⊕ h there. Semantically, *some* combination of r with h-information is forced for every low output on that set.
- **Cheap meetings are already counted.** If one gate computes u ⊕ h = t' as a function, that is the recomputed literal above, and its consumers are degenerate.
- **The remaining case.** Each meeting is a gate G = op(A, B) where A depends on r and B carries h, combined so that G is never ±t'. Under the tie A becomes A|ρ and G becomes op(A|ρ, B|ρ).
  - *Twin type, degenerate:* for example A = r ⊕ p and B = h ⊕ p become equal, the 134-family pattern.
  - *Not locally degenerate:* for example A = r ⊕ p and B = h ∧ s give op(h⊕p, h∧s), which is neither constant nor a twin. G may then merge with some other gate's function, a non-local merge, or not die at all.
- **First unprovable sub-claim (refined MaskedTopReader):**
> In a cone-minimal sorter circuit of width ≥ 3, if t' has exactly one direct reader r = t' ⊕ h in U, and no gate of U computes ±t', then at least two gates of U are `LocalDegen` under the tie, or two gates of U merge non-locally (become equal up to complement to an earlier gate), at least two in total.
  - The two-branch semantics forces meetings on the 2(m−1) low outputs. What it does not force is that a meeting is *local*: a twin input, or a constant input.
- **Not yet checked:** whether a minimal sorter can realise all its meetings in the non-local form. This is checkable in Lean on the 1915 width-3 families with the machine lead's computable defs (count gates satisfying the hypothesis of the refined claim). I have passed the statement to the Lean helper.

## circuit layer and Lemma D (2026-12-20)

New file `SortVsCheck/CircuitLayer.lean`; tests in `SortVsCheck/Tests/AtomTests.lean` (not in the root import).
Build: `lake build SortVsCheck.CircuitLayer` and `lake build SortVsCheck.Tests.AtomTests`. Axioms of everything below: `propext, Classical.choice, Quot.sound`.

- **No new gate-list type.** The layer is `Theta.Der S k g op U V` (distinct non-trivial classes, so `Distinct` is built in) with `LocalDegen j g U V i`.
- **Lemma D was already proved at the `Degen` level** (`degenerate_drop`). New: `lemmaD_atom` (any atom substitution, so `upd x c` and `embAt` alike), `lemmaD_local` (pair tie: `N (fam|tie) + #LocalDegen ≤ N fam`), and `der_le_N` (`k ≤ N S`).
- **Bridge:** `exists_der` gives a derivation for every `SL` family, so the bridge from families to gate lists holds. `DegSix` is defined as `TwoKeyPairTieCount`. Proved: `degSix_imp_pairSix : DegSix → TwoKeyPairSixFrom1` and `strictSeparation_three_of_degSix`.
- **Open Props:** `MaskedTopReaderLocal` (six `LocalDegen` gates) and `MaskedTopReader` (six gates that are `LocalDegen` or `NonLocalMerge`), both over `MaskedReader r k g op U V i`: exactly one gate input is ±(top-pair bit `pos r 0`), it is XOR-combined with a `h` independent of the top pair, and no other gate has such an input. Cone-minimality is not encoded. Gates of a derivation are non-trivial, so "input computes ±t'" means a literal wire.
- **decide-checked examples (`AtomTests`):**
  - Toy model (inputs a, b, z): `toy_der`, `toy_N : N = 4`, all four gates `LocalDegen` under the tie, `toy_kill : N(fam|tie) = 0`. The mask wires are `u = b`, `v = a` (`toy_u`, `toy_v`).
  - 134-family fragment (g4 = a1 ∧ b2 as the concrete "other bits" gate): `frag_exact` shows exactly {g0, g8, g6, g7, g9, g10}, six of seven gates, are `LocalDegen` under `embAt 1 0` (g4 is not). `frag_g9_twin` shows g9's inputs merge.
  - Meeting gate `G = (b0 ⊕ p) ∧ (h ∧ s)`: `meet_exact` shows only the masked reader `A = b0 ⊕ p` is `LocalDegen`; `G` is not.
- **Not done:** the count of the `MaskedReader` hypothesis on the 1915 width-3 families (needs the machine lead's computable defs, which are not on main yet). The fragment and meeting examples are not full derivations of sorters.

### Lead review of the circuit layer (2026-12-20)
- Merged. `SortVsCheck.CircuitLayer` is in the root import. Full `lake build` → "Build completed successfully (5855 jobs)." `lake build SortVsCheck.Tests.AtomTests` → "Build completed successfully (5514 jobs)."; the test file is not root-imported.
- Sorry warnings are unchanged: `Open.lean:17`, `Statements.lean:48, 58, 71`, `TheLemma.lean:26`.
- **Caveat on `MaskedReader` / `MaskedTopReaderLocal`.** They are stated on the unrestricted derivation of S: exactly one gate has an input equal to ±(top bit r). The prose MaskedTopReader is stated in U = S|_{t=0}, *after* the AND/OR/first-non-symmetric layer is removed. In a sorter family the top outputs AND(a0,b0) and OR(a0,b0) usually read both top bits directly, which violates the single-reader hypothesis. So the Lean Prop is **narrower** than the prose claim: its hypothesis rarely holds, and it is not equivalent to it.
- The faithful version needs the derivation of U, the image of S under `upd t false`. `exists_der` gives one, but the gate indices are not related to S's. Left as a follow-up. The Lean Props are kept under their current names, documented here as the narrow form.

## SumSix by double counting: per-pair forced gates (2026-12-21, lead; hand analysis, Lean in progress)

SumSix (machine data): Σ_j max_c D_j(c) ≥ 6·width. Double counting gives Σ_j D_j = Σ_gates #{j : the gate is LocalDegen under the tie at j}. The plan is to bound each pair's share from below.

**Per pair j, any position: at least 2 (proof sketch; being formalised as `pairReaders_two`).**
- **Readers of each bit.** If no gate has an input equal to ±b_j, then every gate function is independent of b_j, by induction over the derivation. But the outputs depend on b_j, so b_j has a reader; likewise a_j.
- **Not one shared reader.** Suppose a single gate G reads both bits and nothing else does. Then G depends only on (a_j, b_j), and every gate function factors through G's value. On the sub-cube where all other bits of a and b are equal, min at j is a_j∧b_j and max is a_j∨b_j. G is one bit, so on two of the points (0,0), (0,1), (1,1) it takes the same value, and on each such pair min or max differs. Contradiction.
- **Conclusion.** So ≥ 2 distinct readers. Each is LocalDegen under the tie at j (its input becomes constant), for both tie values. **Σ_j D_j ≥ 2·width.**

**Per non-top pair j: at least 3 unless the pair is XOR-masked.**
- **Definition.** XOR-masked means every reader has exactly one pair-literal input and is XOR-type, and no gate depends only on (a_j, b_j).
- **(i) A gate G depends only on the pair.**
  - G is constant under the tie.
  - Non-top outputs depend on other bits, so G is not an output and has a consumer H outside the pair-only gates. H is LocalDegen, because its parent is constant.
  - A second reader R exists by the one-bit argument. R ≠ H, since H = R would make R pair-only.
  - So the count is ≥ 3: G, H and R.
- **(ii) A reader is AND-type**, r = (x⊕α)∧y with x a pair literal.
  - Tie with c = α: r becomes constant.
  - A non-top output is never AND-type in a pair literal. For example, with a_j = 0, min_j = ¬s∧b_j is not identically 0, and similarly for the other forms. So r has a consumer s′, which is LocalDegen.
  - If s′ is the other reader R₂ = op(r, b_j), then R₂ is also constant under the tie. The same check shows R₂ is not an output, so its consumer gives the 3rd gate.
  - So ≥ 3.
- **XOR-masked:** only the 2 readers are guaranteed. The masked-pair example (k = b_j⊕m, g = a_j⊕k) shows the reader argument alone gives no more.

**Top pair.** 3 at the restriction level (`step4_split`: AND, OR and the first non-symmetric gate). At the LocalDegen level under the full tie, 2 readers are guaranteed by the argument above. AND(a0,b0) and OR(a0,b0) are outputs and may have no consumers, so the cascade bonus is not available there.

**How far the sum gets.**
- Unconditionally: 2 per pair, so Σ ≥ 2·width.
- If no pair is XOR-masked: ≥ 3 per non-top pair, so Σ ≥ 3·width − 1.
- **Gap to 6·width:** 3 per pair, or 4 per masked pair. In the data the excess comes from (a) cascades: successors of constant gates beyond the first; (b) twins: merged inputs; (c) gates degenerate under *several* ties, where a gate reading literals of two pairs counts once for each. Item (c) is pure double counting, invisible per pair. A gate with literal inputs from pairs j and j′ contributes to both D_j and D_j′. The next lemma to try is a lower bound on such two-pair gates, since comparison chains must combine information across pairs.
## per-pair readers (2026-12-20)

File `SortVsCheck/PairReaders.lean` (no sorry/axiom beyond propext, Classical.choice, Quot.sound).

Proved:
- `pairReaders_two` (Lemma A): for every derivation `Der S k g op U V` whose family has all sorter outputs as wires, and EVERY pair `j` (not only the top), there are two distinct gates `i1 != i2 < k` each having an input equal as a function to `+-a_j` or `+-b_j`. (Step 1: a pair literal with no reader forces every gate, hence every non-trivial output wire, to be independent of it, contradicting min_j = a_j AND b_j; step 2: if all readers are one gate G, agreement of G on two points of the cube `a_i = b_i (i != j)` propagates to all gates and outputs, but min_j/max_j separate two of the three points (0,0),(0,1),(1,1).) It needs only the output-wire hypothesis, not `SL S`.
- `localDegen_two`: hence at least 2 `LocalDegen` gates at `j` (first disjunct), for the family and for the dual family alike. `LDcount_ge_two`, `sum_LD_ge_two`, `two_sum`: `sum_j max(LDcount) >= 2 (w+2)`.
- `SumSix` (named Prop, averaging form: `6 (w+2) <= sum_j max (LDcount j fam) (LDcount j dual)`) and `sumSix_imp_degSix : SumSix -> DegSix` (pigeonhole on the sum), so SumSix also gives three-key separation through `strictSeparation_three_of_degSix`.

Open (named Props only): `PairThreeUnlessMasked` (non-top pair `j`, not `XorMasked` in both the family and dual derivation, then some derivation has >= 3 LocalDegen gates at `j`). Not proved: it needs cone-minimality (every non-output gate has a consumer), which `Der` does not record.

Gap to 6 per pair: guaranteed 2 at every pair (masked pairs), 3 hoped for non-masked non-top pairs (`PairThreeUnlessMasked`); SumSix needs average 6, so 3-4 more per pair remain open. Reader gates alone cannot reach 6 (a single xor-masked reader can be the only two readers); the remaining count must come from const-parent and merged-input gates.

## Interior pair (2026-12-21, lead)

**Data check: the interior claim survives** (machine data in STATUS_twokey6.md; not re-run by me).
- Width 3: D_mid = 7 in all 1915 optimal circuits, and min D_mid = 6 over all 4413 circuits of 17–20 gates. Also D_top ≤ 5 ⇒ D_mid ≥ 8.
- Widths 4–8: there are no non-optimal circuits held, only the repo circuits. Every interior pair there gives 7 (8 in the msb family).
- So "interior pair ≥ 6" holds on all data. At width ≥ 4 the evidence is thin: a few repo circuits, no adversarial sets.

**Lean (`SortVsCheck/InteriorSix.lean`, root-imported; axioms propext, Classical.choice, Quot.sound):**
- `InteriorSix` (open Prop): the fixed tie at pair j = 1 gives ≥ 6 `LocalDegen` gates in the derivation of S or of its dual, for every width w+2 ≥ 3.
- Proved: `degSix_of_interiorSix`, `pairSix_of_interiorSix`, `strictSeparation_three_of_interiorSix`. No pair choice is needed.
- Merged with it: `PairReaders.lean`. It proves `pairReaders_two` (two distinct readers for every pair) and `sum_LD_ge_two` (Σ_j ≥ 2·width), and `sumSix_imp_degSix`. `SumSix` is stated for widths ≥ 3, which avoids the width-2 counterexample.
- Full `lake build` → "Build completed successfully (5875 jobs)."; sorry warnings unchanged.

**Why an interior pair is structurally richer (hand analysis).** Let H be the bits above j and L the bits below.
- **(S1) Outputs above j do not depend on pair j at all**, nor on L. If H(a) ≠ H(b), H decides the order. If H(a) = H(b), then a_i = b_i at every i above j, so the choice does not matter. Hence the pair-j readers serve only the outputs at j and below. (Short to formalise from `sort2`; not done yet.)
- **(S2) Three distinct uses of the pair**:
  - (u1) **Selection at j**: when H differs, min_j and max_j are a_j and b_j routed by s_H. The individual literals must reach both outputs at j.
  - (u2) **The tie case at j**: when H ties, min_j = a_j∧b_j and max_j = a_j∨b_j.
  - (u3) **Direction for L**: when H ties and the pair differs, every lower output is routed by d = [a_j < b_j]. When the pair ties, L decides.
- **The top pair has only (u2)+(u3).** The bottom pair has only (u1)+(u2), with no lower outputs. An interior pair has all three.
- **Under the tie**: (u1) and (u2) collapse, since min_j and max_j become c. (u3) collapses as well: d is undefined, and the lower outputs revert to "H decides, else L decides".

**What can be forced, and where it stops.**
- **Unmasked readers.** Each use needs its own gate reading the pair, or a pair-only gate. A pair-only gate becomes constant, and its consumers then degenerate too. Readers ≥ 3 plus their constant successors would give 6.
- **What is proved.** Readers ≥ 2 (`pairReaders_two`), for every pair.
- **First gap (same as before).** With two XOR-masked readers g = a_j ⊕ m, k = b_j ⊕ m′, all three uses can be served from (g, k), which carry full information about the pair. So "≥ 3 readers" is not forced, at an interior pair any more than at the ends.
- **What the interior position adds.** Both outputs at j need *unmasking* on two different sub-cubes: H-differ needs the literals (u1), H-tie needs AND/OR (u2). The lower routing (u3) needs the direction bit, a third function of the unmasked pair.
- **The hope.** At an interior pair the masks m and m′ must be cancelled for three different purposes, so the cancellations cannot all be shared. Each cancellation becomes a twin or a constant-input gate under the tie. That would give 2 readers + 3 or more cancellations ≥ 5, plus one cascade.
- **First unprovable step.** That the three uses (u1–u3) need **three distinct** mask-cancelling gates. A single gate computing ±a_j (a recomputed literal) serves all three. But then its consumers have a literal input and degenerate: at least one consumer per use, if the uses go to distinct gates.

**Named sub-claim**, prose; Lean needs "use" made precise:
> **InteriorUses.** In a cone-minimal sorter circuit and an interior pair j, the gates that are LocalDegen under the tie at j include two readers and at least one gate per use (u1), (u2), (u3), and these are pairwise distinct. That gives 5. A sixth comes from a constant successor of the use-(u3) gate, whose output feeds all lower routing, so it has a non-output consumer.

The "pairwise distinct" part is where masking could merge uses into one gate. It is the open core.

## InteriorSix refuted; exact-loss version (2026-12-21, lead)

**Refutation.** `CircTest.astraInterior_tables` (AstraInterior.lean, kernel `decide`, no native_decide) exhibits a 36-gate width-3 sorter. Its gates compute distinct classes, and the middle pair has only 4 locally degenerate gates (`degCount`) under either tie. The exact loss there is 11 and 12. So the local count at a fixed interior pair is dead, and **InteriorUses with it**: in that circuit the uses are served through masks with top and bottom parities, and the cancellations are non-local.
- The Lean `InteriorSix` Prop is marked REFUTED in `InteriorSix.lean`.
- The formal refutation of the Prop itself still needs the bridge `degCount` = number of `LocalDegen` gates over `Der` (machine lead's bridge step (c), pending).

**Replacement (`InteriorSix.lean`):**
- `InteriorSixExact` (open Prop) is the fixed interior tie j = 1 with **exact class loss** ≥ 6, for S or its dual. It is `TwoKeyPairSixFrom1` with j fixed.
- Proved: `pairSix_of_interiorSixExact` and `strictSeparation_three_of_interiorSixExact` (axioms propext, Classical.choice, Quot.sound).
- Data: the exact loss at the middle pair is 11 and 12 in Astra's circuit. The local count was 7 on the optimal circuits, and the exact count is at least that.

**Function-level accounting of the exact loss at pair j.**
- **Split.** Split S into I (classes independent of pair j) and D (classes depending on it). Classes in I are unchanged by the tie and stay distinct. So
  `loss = |D| − |new|`, where new = the images of D that are neither trivial nor already in I.
- **Forced members of D:**
  - the outputs at j, min_j and max_j, which become the constant c. These are **always lost**.
  - the lower outputs, i > j, which become residual-sorter outputs. These are lost only if S already contains those residual functions independently of the pair.
  - the readers, which are always lost: a reader r = op(±a_j or ±b_j, y) restricts to op(c, y|), which is a constant, y| or ¬y|.
- **Proved by hand, for a non-top pair: exact loss ≥ 3**, and ≥ 4 when no output at j is a reader.
  - An output at j is never an AND-type reader. For example, with a_j = 0, min_j = ¬s∧b_j is not identically 0.
  - If both outputs at j were XOR readers, min_j = a_j ⊕ y₁ and max_j = b_j ⊕ y₂, with no other readers, then y₂ cannot depend on the pair. But max_j ⊕ b_j = ¬s ∧ (a_j⊕b_j) depends on a_j, a contradiction.
  - So |readers ∪ {min_j, max_j}| ≥ 3, and all of these classes are lost.
  - This is not formalised yet. `pairReaders_two` supplies the readers, and it is a short addition.
- **Gap to 6.** The remaining 2–3 must come from |D| − |new| beyond readers and outputs, i.e. from internal pair-dependent classes whose images coincide.
  - Astra's circuit shows these can be non-local and plentiful (loss 11).
  - A function-level argument would need a lower bound on the internal pair-dependent classes that *any* SL family must contain, minus the new classes the tie can create. The new classes are at most the residual's lower outputs not already in S, plus internal images.
  - I do not have such a bound. In particular, nothing so far limits |new|. A circuit could make the residual-sorter outputs "new" and thereby keep the loss small.
  - So the next precise sub-claim is: **at an interior pair, |new| ≤ |D| − 6**, equivalently exact loss ≥ 6. This is the open statement itself. No smaller function-level piece has been isolated yet.

## Minimal-counterexample frame (2026-12-21, lead)

`SortVsCheck/MinCex.lean` is root-imported. Every theorem depends only on [propext, Classical.choice, Quot.sound]. Full `lake build` → "Build completed successfully" (see the commit); sorry warnings unchanged.
- **`Cex w S`:** S is an SL sorter family of width w+2 with N S ≤ 6(w+2) − 5, i.e. a violation of 6m − 4.
- **`cex_loss_le_five`:** if width w+1 satisfies 6m − 4, which is minimality, then in a counterexample **every tie at every pair, for both values, loses ≤ 5**. Proof: the residual is a sorter family of width w+1 (`tie0_fam`, `tie1_fam`).
- **`loss_ge_two`:** every pair, both values, loses ≥ 2, for any sorter family (`pairReaders_two` + Lemma D).
- **`top_loss_ge_four`:** the top pair, both values, loses ≥ 4 (`step4` and `step4` on the dual).
- **`minCex_frame`:** in a minimal counterexample every one of the 2·width losses lies in [2, 5], and the two top losses lie in [4, 5].
- **`NoMinCex`** (open Prop): no minimal counterexample exists at any width ≥ 3. Proved: `sixMinusFour_of_noMinCex` (it gives 6m − 4 for all m ≥ 2) and `strictSeparation_three_of_noMinCex`. NoMinCex is equivalent in strength to the one lemma's use, but it hands the prover all 2m constraints at once, instead of asking for one good pair.

**Next consequences to extract, not yet done:**
- **(i) Quadrants.** For each class f depending on pair j, its four cofactors f00, f01, f10, f11. Both ties lose ≤ 5, so the cofactor maps on the 00 and 11 quadrants are injective on D away from ≤ 5 collisions each. On the 01 and 10 quadrants, with the higher bits tied, the lower outputs are literals. So a nearly injective cofactor map on 00 must coexist with a heavily collapsing one on 01. The question is whether one class can be "new" under 00, under 11, *and* collapse under 01 for every j. Formalising needs the 01 restriction (insert (0,1) at j) as a second embedding, which is a one-line variant of `embIns`.
- **(ii) Joint double counting.** Σ_j (loss_j^0 + loss_j^1) ≤ 10m. The per-gate data (machine lead) say each gate is lost under about one pair's best tie, so Σ_j loss ≈ N ≈ 6m. That is not a contradiction by itself. A contradiction needs a per-gate lower bound on the number of ties under which a gate is lost. Per the data that number is mostly 1, sometimes 2, never 3 (width 3).

## All local counts refuted; trade-off accounting for MinCex (2026-12-21, lead)

**Marked refuted** (kernel `decide` on tables; the transfer from `degCount` to `LocalDegen` over `Der` is by hand):
- `SumSix` in PairReaders.lean and `DegSix` in CircuitLayer.lean, by `CircTest.astraAllPairs_tables`: a 74-gate width-3 sorter with local count 5 at every pair and both values, and exact losses 19–25.
- `InteriorSix` was already marked.
- Kept, and still valid: `pairReaders_two`, `localDegen_two`, `sum_LD_ge_two`, `lemmaD_local`, and every implication theorem.
- **Intact open statements:** `one_lemma` (`TwoKeyPairSixFrom1`), `InteriorSixExact`, `NoMinCex`.
- Full `lake build` → "Build completed successfully (5887 jobs)."

**Exact-loss accounting at pair j.** Split S into I_j (classes independent of pair j) and D_j (classes depending on it). Then loss_j = |D_j| − |new_j|, where new_j is the set of images of D_j that are non-trivial and not in I_j.

**Output part, exact:**
- For i ≥ j, the outputs min_i and max_i depend on pairs 0..i exactly. If the pairs above i disagree, they decide the order; if all pairs 0..i tie, then a_i = b_i. So **outputs at position i lie in D_j iff j ≤ i**, and Σ_j |D_j ∩ outputs| = Σ_i 2(i+1) = m(m+1). Output dependence is quadratic in m, while N is linear.
- Under the tie at j:
  - the outputs at j become constant (lost: 2);
  - the outputs at i > j become the residual sorter's outputs r_i, which are lost only if r_i ∈ I_j already (S computes r_i independently of pair j);
  - the outputs at i < j are untouched.
- So loss_j = 2 + #{i > j : r_i ∈ S} + (|Int_j| − |new images of Int_j|), where Int_j = D_j minus outputs.

**What a minimal counterexample must look like (consequences of `minCex_frame`):**
- For every j and both values: #{i > j : r_i ∈ S} + |Int_j| − |new internal images| ≤ 3.
- For each j, the internal pair-dependent classes almost all map to *new* classes. The circuit's internal classes that depend on pair j are re-encoded injectively by the tie, apart from 3.
- Astra's circuits do the opposite: many internal classes depend on several pairs and collapse together, giving loss 11–25. They pay for low *local* counts with large N.

**Trade-off target:**
> **Trade-off.** For a sorter family S of width m and a pair j, if the tie at j loses ≤ 5 classes, then S has at least c·(number of pairs below j) classes depending on pair j that map injectively to new classes. These classes, counted over all j with small loss, push N above 6m − 5.

- The structural reason to expect it: tying pair j turns every lower output into a residual output. If S does not already contain those, the residual must build them from images of S's classes. Each lower output needs pair-j-dependent internal classes whose images are new.
- The missing quantitative piece: a lower bound on |Int_j|, the internal classes depending on pair j, in terms of m − j, together with the fact that their images are distinct.
- That is a statement about how many intermediate functions a sorter needs that depend on a given pair. It is not proved, and I have not isolated it further.

**Quadrant route, status.**
- The (0,1) restriction at pair j inserts different constants into the two keys. It needs a variant of `embIns` with two constants. Under it, with the higher pairs tied, the order is decided at j and every lower output becomes a literal.
- Not formalised this round. The two-constant embedding and its sorter lemma (residual = "higher pairs decide, else route a below j") are the next Lean step.

## InteriorSixExact refuted; weak form prepared (2026-12-21, lead)

**Refutation.** `CircTest.astraExact_tables` (AstraExact.lean) is a 128-gate width-3 sorter whose exact loss at the middle pair is 5 under both ties; the coordinator recomputed top (65, 52), middle (5, 5), bottom (53, 53). `InteriorSixExact` is marked REFUTED in InteriorSix.lean and kept for reference. The transfer from tables to `N` is by hand.

**Live forms:**
- `TwoKeyPairSixFrom1`, the current `one_lemma`. Large circuits could refute it with the same trick at every pair.
- `NoMinCex`, equivalently `TwoKeySixMinusFour`. Large circuits cannot refute these, since a counterexample must have N ≤ 6m − 5.

**Prepared `SortVsCheck/TheLemmaWeak.lean`** (root-imported; no sorry; axioms propext, Classical.choice, Quot.sound):
- `TwoKeySixMinusFour := ∀ m ≥ 2, SortFamBound 2 m (6m − 4)`.
- `twoKeySixMinusFour_of_noMinCex` and `noMinCex_of_twoKeySixMinusFour`: the two are equivalent.
- `twoKeySixMinusFour_of_pairSix`: the current one lemma implies the weak form.
- `strictSeparation_three_of_twoKeySixMinusFour`.
- The switch of `TheLemma.lean` to `one_lemma : TwoKeySixMinusFour` is a two-line change. It is not made, as instructed.

Full `lake build` → "Build completed successfully (5893 jobs)."; sorry warnings unchanged.

**What the size bound adds inside MinCex**, where a counterexample has N ≤ 6m − 5 and width m − 1 satisfies 6m − 4:
- Every residual satisfies 6m − 10 ≤ N(S|tie) ≤ 6m − 7, so every residual sorter family is within 3 of tight.
- With the proved base 8 at width 2, the **first possible counterexample is at width 3 with N ≤ 13**. This is exactly the seed question `SortFamBound 2 3 14` (`piece_seed14`). The earlier seed helper estimated the kernel-checked search at about 35× the `sort22_N8` search, so it was not done, and nothing has refuted it computationally.
  - Data: no 3-bit sorter family with N ≤ 13 is known. The best circuit has 17 gates, and SAT runs never found one below 17.
  - So NoMinCex at width 3 is a finite statement that is plausibly checkable with enough engineering.
- **Trade-off using the size bound, not yet proved.** In a MinCex, Σ_j loss_j ≤ 5m and Σ_j loss_j ≥ 2m.
  - Output dependence alone gives Σ_j |D_j ∩ outputs| = m(m+1), against N ≤ 6m − 5. So for m ≥ 6 the average output class depends on more than one pair, which is automatic for outputs and gives nothing.
  - The needed piece is about *internal* classes. With N ≤ 6m − 5 and 2m outputs, at most 4m − 5 internal classes exist. Each pair j needs its lower-output routing (2(m−1−j) outputs) re-built in the residual from images of pair-j-dependent internal classes, and these are mostly new because loss_j ≤ 5.
  - A counting lemma of the form "the residual of the tie at j needs ≥ f(m−j) new internal images" would, summed over j, exceed 4m − 5 once Σ_j f(m−j) is superlinear. I have no such f.

## After the switch to `one_lemma : 6m − 4` (2026-12-21, lead)

**Marked refuted (table level, `astraFive_tables`: a 224-gate width-3 sorter losing exactly 5 under all six ties; the transfer to `N` is by hand), nothing deleted:**
- `TwoKeyPairSixFrom1` (PairTie.lean);
- `TwoKeyTopSixFrom1` (SeedFree.lean), which implies it;
- `TwoKeyPairTieSixDegenerate` (TwoKeyPairDegenerate.lean), which implies it;
- `TwoKeySixResidualOpen` (TwoKeyTopPieces.lean), which implies `TwoKeyTopSixFrom1`.
- **Not marked:** `TwoKeyTopSix` (widths ≥ 4 only). Width-3 circuits do not touch it, and it has no known refutation.
- **Pointer updated:** `InteriorSix`'s note now cites the formal `not_interiorSix`.
- Full `lake build` → "Build completed successfully (5899 jobs)." The sorry warnings are the statement files plus `TheLemma.lean:30` (`one_lemma`).

**(a) Width 3, size-aware: the structure of a hypothetical counterexample.** The first possible counterexample to NoMinCex is a 3-bit sorter family S with N(S) ≤ 13. By `minCex_frame` with the proved base 8 at width 2:
- every one of the six tie residuals is a 2-bit sorter family with 8 ≤ N ≤ 11;
- the two top residuals have N ≤ 9, since the top loss is ≥ 4.

If `Width2Nine` (N ≥ 9 at width 2, supported by exhaustive search but not kernel-checked) is assumed:
- both top residuals are **optimal 2-bit families** (N = 9 exactly), and the top losses are exactly 4;
- every other tie loses 2–4.

**Structured route** (a plan, not done):
- A 6-variable function f is determined by its four top-pair cofactors f00, f01, f10, f11. The two top ties see f00 and f11. So every class of S has (f00, f11) ∈ (R0 ∪ trivial) × (R1 ∪ trivial), where R0 and R1 are optimal 2-bit sorter families.
- The machine data list 33 optimal 9-gate 2-bit circuits; up to symmetry there are fewer families.
- The outputs fix their own cofactors. The low outputs on the 01 and 10 quadrants are literals: there the top pair decides the order.
- So the search is over pairs (R0, R1) of optimal families, plus 13 − |outputs| internal classes whose 00 and 11 cofactors come from R0, R1 and whose 01 and 10 cofactors are constrained by the SL derivation. This is far smaller than blind enumeration, and it is the analogue of the "rigid restricted family" method behind `sort22_N8`.
- Its prerequisites:
  - `Width2Nine` in Lean, for the exact top residual; without it the residuals have N ∈ {8, 9} and the search also needs the 8-class near-families;
  - the list of optimal 2-bit families, as a kernel-checked classification.

**(b) A lemma "all ties lose ≤ 5 ⇒ N ≥ f(m)" with f above 6m − 5: none found.**
- `astraFive` shows that without a size bound N can be large while every loss is 5. So f must be proved by a counting argument that uses smallness, not by contradiction with losses alone.
- The data say otherwise in the small regime. The optimal circuits have some tie loss ≥ 6: the min over optimal 3-bit circuits of the max exact loss is ≥ 7.
- So the expected shape is: **small N forces a large loss at some pair, while large N allows small losses**. That is a trade-off with N on both sides. I have not found the counting invariant.

## TwoKeyBase9 and the size-aware sixth (2026-12-21, lead; hand analysis)

**Frame at width 2.** Let S be a 2-bit sorter family with N(S) = 8, the hypothetical counterexample to `TwoKeyBase9` (8 is proved by `sort22_N8`).
- Each tie residual is a family on 2 variables. On 2 variables there are only **5 non-trivial classes** up to complement: four AND-type and one XOR. So N(residual) ≤ 5 always.
- **Bottom tie** (a1 = b1 = c): the residual R1 contains AND(a0,b0) and OR(a0,b0), the top outputs, which are untouched. Every class of S independent of pair 1 lies in R1 unchanged.
- **Top tie:** the residual R0 contains AND(a1,b1) and OR(a1,b1), the images of the bottom outputs. Loss ≥ 4 (`top_loss_ge_four`), so N(R0) ≤ 4.

**Does Astra's interior-five argument (PAIR_FIVE.md) apply to the bottom pair?**
- Read for this purpose, not verified line by line. Its slices use only the *higher* bits: order them strictly to get the projections, tie them to get AND and OR.
- I see no use of lower bits, so it appears to cover the bottom pair at every width ≥ 2. It cannot cover the top pair, which has no higher bits. This needs the reviewer (three-key lead) to confirm.
- **If it holds,** the bottom tie loses ≥ 5, so N(R1) ≤ 3: R1 = {AND0, OR0} plus at most one class.
  - Hence at most 3 classes of S are independent of pair 1, and at most 4 are independent of pair 0.
  - The two bottom outputs depend on both pairs. So |D0 ∩ D1| ≥ 2, and the remaining classes are tightly constrained.
- **The route to 9.** This is exactly the rigidity the `sort22_N8` kernel search exploited one level weaker. With "R1 has ≤ 3 classes, for both tie values" the search space shrinks by a large factor:
  - every class's two bottom-tie cofactors lie in a 3-element set;
  - every class's top-tie cofactors lie in a 4-element set.
  - Whether it then fits kernel `decide` is untested.
  - **Plan:** (1) formalise the bottom-five argument for the bottom pair at width 2; (2) a kernel search over 4-variable families with both cofactor constraints.

**The size-aware atom at general width.** Taking Astra's interior-five as given (size-free):
> **SixthClass.** If S is a two-key sorter family of width m ≥ 3 with N(S) ≤ 6m − 5, and the width-(m−1) bound holds, then some tie loses ≥ 6.

This is `NoMinCex` restated, now with 5 available unconditionally at interior pairs. So the size-aware gap is exactly one class per level.

**What Astra's proof structure says the sixth must be.**
- The proof shows that losses ≤ 4 are impossible, because the lost set always contains 2 outputs plus ≥ 2 readers, and these cannot be all.
- At loss exactly 5 the lost set is the 2 outputs, the readers, and one more of:
  - (i) a third reader;
  - (ii) the class X = output ⊕ x, when an output reads a literal x (X vanishes on both ties);
  - (iii) a successor of a reader that is constant on that tie;
  - (iv) a non-local merge.
- In Astra's 224-gate circuit, loss 5 at all six ties is bought with a large N.
- **Size-aware sixth.** In a small family, a pair with loss exactly 5 at both values should force one of (i)–(iv) to occur twice. The guess is that the masks needed to avoid it cost about (m − j) extra classes for the routing below pair j, which violates N ≤ 6m − 5.
- Not proved. The next concrete step is to enumerate, in Lean on the machine lead's tables, the loss-5 configurations at width 3. Which of (i)–(iv) supplies the fifth, and what is N in those circuits?

## SixthSplit: S1–S5 in Lean (2026-12-21, lead)

`SortVsCheck/SixthSplit.lean` is root-imported, with no sorry, axiom or native_decide. `s3_exact` and `sixthSplit_assembly` depend only on [propext, Classical.choice, Quot.sound]. Full `lake build` → "Build completed successfully" (commit below).

**Open statements (all `def … : Prop`):**
- `S1 m0`: `SortFamBound 2 m0 (6m0 − 4)`.
- `S2`: at every interior pair (0 < j < m−1), some tie value loses ≥ 5. This is PAIR_FIVE's claim.
- `S4`: a tie at an interior pair losing exactly 5 loses only S4-type gates. A gate is S4-type if it is ±output at level j (min or max), or has an input equal to ±a_j or ±b_j (a reader), or is ±(output_j ⊕ literal_j) (a swap class).
- `S5 m0`: for widths > m0, a minimal counterexample (N ≤ 6m − 5, bound at width m − 1) has an interior pair j such that every tie at j (on S or on its dual) losing ≥ 5 also loses a non-S4-type gate, in every derivation.

**Proved:**
- `s3_exact` (S3 from S2 and minimality): in a minimal counterexample, **N = 6m − 5**. At every interior pair, the tie value given by S2 loses exactly 5, and its residual has exactly 6(m−1) − 4 classes.
- `sixthSplit_step` and `sixthSplit_assembly`: S1 m0 → S2 → S4 → S5 m0 → ∀ k, `SortFamBound 2 (m0+k) (6(m0+k) − 4)`.

**Wording changed from the channel** (recorded in the file header):
- **S2:** "interior" and "some value", which is what PAIR_FIVE claims, instead of "every non-top tie".
- **S3:** exact 5 only for the S2 value. The other value is only known to lose ≤ 5.
- **S4:** the inclusion "every lost gate is S4-type", instead of "exactly 2 outputs + 2 readers + 1 swap". The assembly needs only the inclusion.
- **S5:** "every tie at j with loss ≥ 5 loses a non-S4 gate", over both values and every derivation. The sixth class must sit at the tie S2 supplies, and S5 does not know that tie's value.
- Ties at value 1 are handled as value-0 ties of the dual family throughout.

`TwoKeyBase9` is parked, as instructed.

## Lost sets per level: Disjoint + Survivors (2026-12-21, lead)

`SortVsCheck/LostSets.lean` is root-imported, with no sorry, axiom or native_decide. The assembly theorems depend only on [propext, Classical.choice, Quot.sound].

**Lost set.** In one derivation of S, `Lost g j c` = {i < k | lostGate (embIns (w+1) c j) g i}. Its size is the exact loss (`lost_card`, from `der_exact_loss`).

**Open statements:**
- `FiveNT`: every non-top level j has a value c with loss ≥ 5. The tie is taken directly with `embIns … c j`.
- `Disj`: for would-be counterexamples (N ≤ 6m − 5) and every value choice c with c 0 = 0 that satisfies the five:
  - the lost sets of distinct non-top levels are disjoint;
  - the top set is disjoint from every level ≥ 2;
  - the top set shares at most 1 element with level 1.
- `Surv`: for the same S and c, at least m − 2 gates are lost at no level.

**Proved:**
- `union_card`: the union of the lost sets has ≥ 5m − 2 elements. That is 4 at the top, plus 5 per non-top level, minus the one allowed overlap.
- `lostSets_assembly`: FiveNT → Disj → Surv → `SortFamBound 2 m (6m − 4)` for every m ≥ 3, with **no induction and no minimal counterexample**.
- `strictSeparation_three_of_lostSets`.

**Wording choices, recorded in the file header:**
- **(1) Value-1 ties are taken directly**, not via the dual family, so that every lost set lives in one derivation and can be intersected.
  - So FiveNT is S2 only up to the unformalised identity "tie at 1 on S = tie at 0 on dual S".
  - It covers *all* non-top levels, including the bottom. PAIR_FIVE is written for interior levels, so the bottom case must be checked.
- **(2) The top uses value 0**, where ≥ 4 is proved, so it needs no hypothesis.
- **(3) Disj and Surv cover every value choice satisfying the five**, since they cannot know which value FiveNT picks.
- **(4) Disj and Surv carry the hypothesis N ≤ 6m − 5.** This is allowed because the assembly argues by contradiction.

**Data** (machine lead, width 3; not re-run by me): in every all-≤5 circuit the union is 14 with exactly one top/middle overlap, and careFive22 has 8 = r − 14 survivors. That is consistent with Disj and Surv: m − 2 = 1 survivor is needed and 8 are present.

## DeepSix (2026-12-21, lead)

`SortVsCheck/DeepSix.lean` is root-imported, with no sorry or axiom. The theorems below depend only on [propext, Classical.choice, Quot.sound]. Ties are as in `SixthSplit.S2`: value 0 is `embAt w j` on S, value 1 is the same on `S.image dual`.

**Open statements:**
- `DeepSix`: every two-key sorter family of width m ≥ 4 has a level j ≥ 2 and a tie value with exact loss ≥ 6. No size hypothesis.
- `DeepSixSmall`: the same, only for N ≤ 6m − 5. Proved: `deepSixSmall_of_deepSix`.
- `BlockSix2At2` (finite): the instance of `BlockSix 2` (BlockRoute.lean) at residual width 2. A width-4 family with N ≤ 19 has a width-2 sorter family S′ with N S′ + 12 ≤ N S. Proved: `blockSix2At2_of_blockSix2`.

**Proved assemblies:**
- `deepSix_step`: DeepSixSmall turns the bound at width m − 1 into the bound at width m, for m ≥ 4.
- `deepSix_from_width3`: DeepSixSmall + `SortFamBound 2 3 14` ⇒ 6m − 4 for all m ≥ 3.
- `deepSix_from_width4`: DeepSixSmall + `SortFamBound 2 4 20` ⇒ 6m − 4 for all m ≥ 4.
- `base4_of_base3`: DeepSixSmall + the width-3 base gives the width-4 base. So **width 4 (20) is the weakest single base**.
- `base4_of_blockSix2At2`: the width-4 base from the *proved* width-2 base (8) and `BlockSix2At2`.
- `strictSeparation_three_of_deepSix4`: DeepSixSmall + `SortFamBound 2 4 20` ⇒ three-key separation at every width. Widths ≤ 4 come from the proved cells; widths ≥ 5 from 6m − 4 at m ≥ 4.
- `strictSeparation_three_of_deepSix_block`: DeepSixSmall + `BlockSix2At2` ⇒ three-key separation at every width.

**Remaining hypotheses for three-key separation at every width:**
- `DeepSixSmall`, the infinite family of statements, plus
- **one** of these finite statements:
  - `SortFamBound 2 4 20`, or
  - `BlockSix2At2`, or
  - `SortFamBound 2 3 14`.

The width-5 base and `BlockSix 3` are **not** needed: DeepSix applies at width 5 (level 2 or 3 exists), so the step 4 → 5 is covered.

Full `lake build` → "Build completed successfully"; sorry warnings unchanged.

## Reduction to three open statements; DeepSix = A + C (2026-12-21, lead)

`SortVsCheck/DeepChain.lean` is root-imported. Both theorems depend only on [propext, Classical.choice, Quot.sound]. Full `lake build` → "Build completed successfully (5943 jobs)."

**(1) `strictSeparation_three_of_deep_pair_base9`:** `DeepSixSmall → PairFiveAt3 → TwoKeyBase9 →` three-key separation at every width W ≥ 1.
- The chain: `seed14_of_base9` gives 14 at width 3, `base4_of_base3` gives 20 at width 4, and `strictSeparation_three_of_deepSix4` finishes.
- `PairFiveAt3` fits as stated, with no change.

**(3) DeepSix split** (deep levels j ≥ 2, width ≥ 4, ties as in `SixthSplit`):
- `DeepA` (open): at every deep level, (S2) some tie value loses ≥ 5, and (S4) in every derivation of S or of its dual, a tie losing exactly 5 loses only S4-type gates.
- `DeepC` (open): some deep level j at which every tie losing ≥ 5 loses a gate that is not S4-type. That gate is the "carrier", the sixth class.
- `deepSix_of_A_C : DeepA → DeepC → DeepSix` (proved).
- Piece B (a pure-prefix class exists) is not needed for the assembly. It belongs to the proof of C.

**(2) `TwoKeyBase9`:** a helper is attempting a kernel-checked proof or a reduction. It builds on `sort22_N8` plus new pruning: the top-tie residual is a width-1 family with ≤ 4 classes, and the bottom-tie residual is a 2-variable family with ≤ 5 classes.

## Deep C split by reader shape (2026-12-21, lead)

`SortVsCheck/DeepCShape.lean` is root-imported. No sorry or axiom; the theorems below depend only on [propext, Classical.choice, Quot.sound]. A *reader* (`ReaderJ j`) is a gate with an input equal to ±a_j or ±b_j.

**Proved:**
- `unary_cases` (the core of C-shape): a binary operation with one argument fixed is constant, the identity or negation. So under the tie a reader restricts to a constant or to ± its other input.
- `lost_of_degen`: a `Degen` gate is lost (`lostGate`), in any derivation.
- `lost_of_const_input` (C-const): a gate with an input restricting to a constant is lost.
- `reader_lost`: every reader of level j is lost under the tie at j.
- `deepC_of_pieces : CPieces → DeepC`, and `deepSix_of_A_pieces : DeepA → CPieces → DeepSix`.

**Open statements:**
- `CConstSuccAt j`: every reader of level j that restricts to a constant has a successor that is not S4-type.
- `CMaskedAt j`: if no reader restricts to a constant, a tie at j losing ≥ 5 loses a non-S4-type gate.
- `CPieces`: in every sorter family of width ≥ 4, some deep level j carries both statements, in every derivation of S and of its dual.

**Wording changed, recorded in the file header:**
- **(1) C-shape** is proved as the dichotomy "constant or ± co-input". The names R1, R2 and R3 only classify which tie value gives the constant, and the split on "some reader is constant" already covers that.
- **(2) CConstSucc** requires the non-S4 successor to *exist*. A constant reader with no successor gives nothing.
- **(3) C-masked** becomes "no reader restricts to a constant". That is the complementary case, and it includes R2 readers at their non-constant value, so **R2 needs no separate reduction**.
- **(4) Same level.** Both pieces must hold at the same deep level, chosen per family.

**Status of the reduction:** three-key separation follows from DeepA, CPieces, `PairFiveAt3` and `TwoKeyBase9`. `DeepSixSmall` is implied by DeepSix, which is implied by DeepA + CPieces. The `TwoKeyBase9` helper is still running.

## Interior deep levels and the third-reader branch (2026-12-21, lead)

`SortVsCheck/DeepInterior.lean` is root-imported, with no sorry or axiom. Both assembly theorems depend only on [propext, Classical.choice, Quot.sound].
- `IDeep j`: 2 ≤ j ≤ m − 2. It exists for every m ≥ 4.
- `IDeepA` (open): `DeepA` restricted to interior deep levels.
- `IDeepC` (open): some interior deep level at which every tie losing ≥ 5 either **loses ≥ 6** (which covers a third lost reader) **or loses a non-S4-type gate**.
- `deepSix_of_IA_IC : IDeepA → IDeepC → DeepSix` (proved).
- `ConstReaderExistsAt j` (open): in the derivation, some reader of level j restricts to a constant under the tie.
- `IConstPieces` (open): at some interior deep level, `ConstReaderExistsAt` and `CConstSuccAt` hold, in every derivation of S and of its dual.
- `iDeepC_of_const : IConstPieces → IDeepC` and `deepSix_of_IA_const` (proved).

**Wording, recorded in the file header:**
- **(1) Interior deep** = `2 ≤ j.val ≤ w` at width w + 2.
- **(2) The third-reader count** "2 outputs + swap + ≥ 3 readers ⇒ ≥ 6" is entered as the branch "loss ≥ 6". The named version needs the gates to be distinct lost indices (an output may itself be a reader). It is a sufficient condition for that branch, not a separate piece the assembly needs.
- **(3) `ConstReaderExists` replaces `CMasked`**, since the data have no masked deep tie.

**Which pieces can be proved from the sorter's function: none of the three open ones yet.**
- `ConstReaderExists`: a reader restricts to a constant at value c only if it reads both bits, or it is AND-type with controlling value c. A reader set that is entirely XOR-masked is semantically possible (the masked-pair example earlier in this file). Excluding it needs circuit-level reasons: the data say it never happens at deep levels.
- `CConstSucc`: a constant reader at an interior level should feed the comparison of the lower levels, so it should have a non-output, non-reader successor. Semantically, the lower outputs depend on diff_j through the comparison. But that dependence can route through a reader or a swap gate first. No proof yet.
- **The third-reader count** is a counting fact once the six gates are known to be distinct lost indices. Distinctness of outputs from readers is the missing step.
- **Proved in general:** every reader is lost, and every successor of a constant reader is lost (`reader_lost`, `lost_of_const_input`).

## Isolated levels: path lemma proved, NoIsolatedDeep the atom (2026-12-21, lead)

`SortVsCheck/Isolated.lean` is root-imported, with no sorry or axiom. `frontier_lost_untyped` and `strictSeparation_three_of_isolated` depend only on [propext, Classical.choice, Quot.sound]. Full `lake build` → "Build completed successfully (5957 jobs)." Sorry warnings unchanged.

**Proved:**
- **P1** `outJ_dead`, `swap_dead`: under the tie at j (value 0), both level-j outputs restrict to the constant 0, and so does every swap class (output_j ⊕ literal_j).
- `dead_iff_norm` and `norm_dead`: deadness depends only on the normal form.
- **P2:** already proved (`lost_of_const_input`).
- **P3 (frontier form)** `frontier_lost_untyped`: a gate that is *not dead* but has a *dead gate input* is lost and is **not S4-type**.
- **P5** `iDeepC_of_noIsolated : NoIsolatedDeep → IDeepC`, and `deepSix_of_IA_noIsolated : IDeepA → NoIsolatedDeep → DeepSix`.
- **Corollary** `strictSeparation_three_of_isolated : IDeepA → NoIsolatedDeep → PairFiveAt3 → TwoKeyBase9 →` three-key separation at every width.

**Open:**
- `NoIsolatedDeep`: every sorter family of width ≥ 4 has an interior deep level j such that every derivation of S and of its dual has a frontier gate at j.
- Also still open: `IDeepA`, `PairFiveAt3`, `TwoKeyBase9`.

**The coordinator's P3 argument, checked; all three claims hold:**
- **"A reader whose other input is a dead gate is dead": true.** Its literal input and the dead gate both restrict to constants, so the gate restricts to op(const, const).
- **"g_{k+1} is lost, even when its other input's class is itself lost": true.** g_{k+1} is not dead, so it restricts to ± v|, where v is its other input.
  - If v is a literal, or v| is trivial, then g_{k+1}| is trivial.
  - Otherwise v is an earlier gate with a nontrivial restriction and the same normal form, which is `lostGate`'s second clause.
  - Whether v is lost elsewhere does not matter (`lost_of_degen`).
- **"Untyped": true.**
  - Outputs and swaps are dead (P1), so a gate with their normal form is dead.
  - A reader clause would put a level-j literal in the other slot, which makes the gate dead.
  - A gate input is never a literal (`Der.nt`), so the dead-gate slot cannot also be the literal slot.
- **Tie value 1** is handled through the derivation of S.image dual, as in the other files.

**Wording change: Isolated is defined by the frontier.** "No non-dead gate has a dead gate input" replaces "no dead gate has a path to an output of another level".
- The path version implies a frontier gate whenever the other-level outputs are not dead (P4), since the first non-dead gate on the path is one.
- So `NoIsolatedDeep` in the frontier form is the weaker statement, hence easier to prove, and the assembly needs neither the path argument nor P4.

## NoIsolatedDeep is refuted at table level by deepFive4 (2026-12-21, lead)

**Logically, what `not_deepSix` gives** (DeepSixRefute.lean, machine lead) together with `deepSix_of_IA_noIsolated`:
- It refutes `IDeepA ∧ NoIsolatedDeep`.
- It does **not** refute `NoIsolatedDeep` alone, because `IDeepA` is unproved.

**Direct check (`SortVsCheck/Tests/IsolatedCheck.lean`, not root-imported).** The theorem `deepFive4_no_frontier` (kernel `decide +kernel`, axioms [propext, Classical.choice]):
- In the gate list `deepFive4` (width 4, input layout 2l + i), **no gate is a frontier gate** at level 2 or level 3, for either tie value.
- The dead gates are {19, 20, 23} at level 2 and {0, 21, 22, 24} at level 3 (outputs and swaps). None of them feeds a non-dead gate.
- Width 4 has only one interior deep level (j = 2). So **`NoIsolatedDeep` fails on this family at table level**.
- Deadness at value 1 is checked directly on the rows a_j = b_j = 1. This equals deadness at value 0 in the dual derivation, since a dual gate is the complement of the original gate under input complement.
- **Not formal yet:** carrying this over to `FrontierJ` over `Der` would use the gate-list ↔ `Der` bridge (CircTestDer.lean) plus a `DeadJ` ↔ table lemma. That transfer is by hand, so `not_noIsolatedDeep` is not a Lean theorem yet.
- **Still valid:** P1, P3 and the assembly theorems.

## Top block of two levels: dead gates, frontier, and a split of BlockSix 2 (2026-12-21, lead)

`SortVsCheck/TopBlock.lean` is root-imported, with no sorry or axiom. The main theorems depend only on [propext, Classical.choice, Quot.sound]. The block tie on width w + 3 fixes levels 0 and 1 to the values (c0, c1). It is a single atom substitution, `blk w c0 c1` (two `embIns` inserts, with *any* values, so no dual detour is needed).

**Proved:**
- `blk_atom`, `blk_image` (the block residual equals two successive single ties), `sort2_embIns_wires` (single ties with any value keep the sorter wires), and `blk_fam` (the residual is a sorter family of width w + 1).
- `out0_dead`, `out1_dead`, `out_blk_const`, `lit_blk_const`, `swapB_dead`: the four block outputs, the four block literals, and every swap class output_l ⊕ literal_l′ (l, l′ ∈ {0, 1}) restrict to constants.
- `blk_frontier_lost_untyped`: a gate that is not dead under the block tie but has a dead gate input is lost and **not block-typed**. Block-typed means a block output, a reader of a block literal, or a block swap.
- `topBlock2_of_split : TopBlockSplit → TopBlock2`. The frontier gates are lost and untyped, so they are disjoint from the typed lost gates.
- `topBlockSplit_of_ten_two : TypedTenTwoFrontier → TopBlockSplit`.
- `blockSix2_of_topBlock2 : TopBlock2 → BlockSix 2`, which holds even without the size hypothesis.

**Open statements:**
- `TopBlock2`: every sorter family of width ≥ 3 loses ≥ 12 under the top block tie, for some tie vector.
- `TopBlockSplit`: for some tie vector, in every derivation, |typed lost| + |frontier| ≥ 12.
- `TypedTenTwoFrontier`: for some tie vector, in every derivation, |typed lost| ≥ 10 and |frontier| ≥ 2. These are the coordinator's 10 (4 outputs, ≥ 4 readers, 2 swaps, when distinct) and 2.

**Not proved: a typed lower bound.** "Typed lost ≥ 10" needs those gates to be distinct indices.
- Outputs can be XOR readers of literals, and a reader can read literals of both levels.
- Only these are proved in general:
  - the 4 outputs are dead;
  - readers are lost, with ≥ 2 distinct readers per level (`pairReaders_two`);
  - any frontier gate is an extra lost gate.
- A provable typed count needs the outputs and the readers to be shown distinct, and the readers of the two levels to be shown distinct. That is open, and it is the precise next sub-piece.

**Route status:** `BlockSix 2` now follows from `TopBlock2`. `strictSeparation_three_of_blockSix23` still also needs `BlockSix 3`, or a base at width 5 (BlockRoute.lean).
## TwoKeyBase9 (2026-12-21)

**Not closed.** `TwoKeyBase9` (every SL family containing the four 2-bit two-key sorter outputs has >= 9 classes) is reduced to two finite kernel statements, but those two statements are not yet kernel-checked (the kernel check exhausts memory, about 13 GB, in the first minutes).

Proved, standard axioms only (`#print axioms twoKeyBase9_of_fin9`: propext, Classical.choice, Quot.sound; no sorry, no native_decide):
- `SortVsCheck.twoKeyBase9_of_fin9 : Fin9 0 -> Fin9 2 -> TwoKeyBase9` (`Tiny/Sort22dBase9.lean`).
- `Fin9 p` (named finite Prop): exists lists `U0 U1`, `FM0 FM1` such that
  (a) `gsearchX (indepAdm p c) [rs p c 52800, rs p c 64908] (finM Uc FMc) 5 [] = true` for c = false, true (rigidity of restricted families with <= 5 classes), and
  (b) `gm p U0 U1 tgM 8 6 [41120, 64250] (stF p false U0 FM0 B) (stF p true U1 FM1 B) = true` (canonical-order gate-list search for <= 8 classes).
  Data (`Tiny/Sort22dData.lean`, generated by `data/twokey22/gen_fam_data.cpp`): per (p, c) a universe of 59 restricted classes and 366 rigid families (9 of size 4, 357 of size 5) as (bitmask, size) pairs.

Lean framework (`Tiny/Sort22d.lean`, `Tiny/Sort22dFin.lean`), all proved:
- `keyc`, `keyc_of_hit`: canonical class key.
- `gsearchX`, `gsearchX_sound/cover`, `rigid5`: continuing canonical-order search; every <= 5-class restricted family lies in one listed family mask (size <= N).
- Canonical order lemma: `VL`, `VL_swap`, `canon_exists_o`, `canon_exists` (any generated gate list can be reordered so that a gate smaller than its predecessor is used only if it needs the predecessor; proof by minimal weight sum, adjacent swap).
- `gm`, `gm_sound`, `gm_cover`: main search carrying the lists of still-compatible family masks for both constants; prunes unless some compatible family F has |F| + (dead gates) <= 6.
- `eight_for_p`: assembly for one variable (family with N <= 8, both restrictions N <= 5, finite checks => False).

Numbers (compiled `#eval` of the Lean search `cntM` equals the C++ mirror `data/twokey22/m9_canon_fam.cpp`): 9,457 nodes and 244,924 child evaluations per variable, 0 solutions (48 root children; subtree sizes up to 69k nodes, the largest from root code 13260). The unreduced ordered search has 1.57M child evaluations; canonical order gives 6.4x, the family-mask state is what makes the node count small.
Remaining problem is cost per node in the kernel: compiled Lean takes 140 s per variable for the main search (kernel is about 50x slower per step, so hours), and the K = 5 rigid searches (4.6k nodes each, 4 of them) ran out of memory at 13 GB. Ideas not yet done: hoist per-candidate recomputation (`prevCands`, `uncT`) out of the filter lambda; restrict candidates before generating all 225 raw pairs (only target classes at nodes with budget = uncovered targets); chunk the root (48 children) and the rigid searches into separate theorems so each kernel run stays under a few GB; use p = 0 only plus the a/b swap symmetry. Estimated kernel cost with these: still tens of minutes per variable.
Files: `Tiny/Sort22d{,Data,Fin,Base9}.lean`; scratch mirrors `data/twokey22/{m9_canon_fam,gen_fam_data}.cpp`, `cntM_eval.lean.txt`.

## Top block trade-off (2026-12-21, lead)

**TopBlock.lean header:** `TypedTenTwoFrontier` is recorded as **REFUTED on data as a split**, with the old statement, the new one and why. The data come from the ladder lead (typed, untyped) = (9, 4) ×791, (8, 5) ×279, (9, 5), (8, 6), and the machine lead's 14 = 7–8 + 6. The minimum of typed + untyped is 13. The proved implications stay.

**`SortVsCheck/BlockTradeoff.lean`** is root-imported, with no sorry or axiom. Its theorems depend only on [propext, Classical.choice, Quot.sound].
- **`TypedPlusUntyped`** (open): for some tie vector, in every derivation, |frontier| ≥ 2 + (10 − |typed lost|). Every missing typed class is paid by one extra frontier gate.
  - Proved: `topBlockSplit_of_tradeoff` and `topBlock2_of_tradeoff`.
  - It is stronger than `TopBlockSplit` when typed ≥ 11 (it still asks for 2 frontier gates). That is consistent with the data, where typed ≤ 10.
- **Charging, easiest case (proved):**
  - `reach_frontier` (the path lemma): a dead gate with a feed path to a non-dead gate yields a frontier gate.
  - `bothReader_dead`: a gate whose two inputs are both block literals is dead.
  - `bothReader_charge`: a both-reader that reaches a non-dead gate yields a lost, untyped frontier gate.
- **Not proved:** that distinct coincidences are charged to *distinct* frontier gates. This is the injectivity of the charging map, and it is the next piece.
- **Not started:** the ladder lead's split (level 1 hidden ⇒ the masks die under the block tie, `HiddenTopMaskColl`; not hidden ⇒ level 1 alone loses ≥ 6) would give a different route.

## TypedPlusUntyped refuted; lost = dead + frontier + rest (2026-12-21, lead)

`SortVsCheck/BlockTradeoffRefute.lean` is root-imported. Both main theorems depend only on [propext, Classical.choice, Quot.sound].
- **`not_typedPlusUntyped`** (proved): it follows from `not_topBlockSplit` (the machine/adversary lead's `advC`, 17 gates at width 3, with typed lost ≤ 8 and frontier ≤ 2 at every tie vector) via the proved `topBlockSplit_of_tradeoff`. The Prop is marked REFUTED in BlockTradeoff.lean (old/new/why). The path lemma and the both-reader charging stay valid.
- **`dead_lost`:** every dead gate is lost.
- **`lost_split`:** |lost| = |dead| + |frontier| + |rest|. Here *rest* = lost, not dead, with no dead gate input; this covers non-local merges and the width-3 lost gates without a dead input. The three sets are disjoint.
- **`DeadFrontierRest`** (open): for some tie vector, |dead| + |frontier| + |rest| ≥ 12 in every derivation.
  - `topBlock2_iff_dfr` proves this is **equivalent** to `TopBlock2`. It is the coordinator's suggested restatement, but as a bookkeeping identity it is not weaker.
  - Progress needs separate lower bounds on the three terms. Data: the total is ≥ 13 everywhere, the frontier can be 0, and typed + frontier can be 10.
  - The natural next piece is a lower bound on |dead|. The dead classes include the 4 block outputs, both-readers, swaps, and anything computed only from dead gates (e.g. a0 ⊕ b0 from the two level-0 outputs). These are all functions of the block bits alone, up to the constant tie.

## MidSeq 5: the hidden level 1 (2026-12-21, lead)

`SortVsCheck/MidFive.lean` is root-imported, with no sorry or axiom. Its theorems depend only on [propext, Classical.choice, Quot.sound]. Setting: width w + 3, the level-1 tie at c1 first, then level 0 at c0, whose composite is `blk w c0 c1` (`blk_comm`, BlockSeq.lean). In one derivation, L1 is the set of gates lost under the level-1 tie and LB the set lost under the block tie.

**Proved:**
- `lost_mono`: **L1 ⊆ LB**. A gate lost under the first tie stays lost under the block tie: triviality and normal-form equality survive a further atom substitution, and a merge partner that becomes trivial makes the gate trivial.
- `extra_card`: **|LB \ L1| + N(block residual) = N(R1)**. The extra block losses are exactly the second (top) tie's loss on the level-1 residual.
- `midSeq5_of_extra : Hidden5Extra → MidSeq 5`.
- `masks_extra`: under `HiddenTopMaskColl`, every mask of a level-1 reader (of a hidden level 1) that survives the level-1 tie lies in LB \ L1. In other words the masks are extra block losses.

**Open: `Hidden5Extra`.** If the level-1 tie at c1 loses exactly 5, then for some c0, |LB \ L1| ≥ 7 in every derivation.
- By `extra_card` it is **equivalent to MidSeq 5**. Its use is that the mechanism statements now place *gates* in the extra set.
- Data (coordinator): the second tie loses ≥ 9 given K = 5, so there is slack 2.
- **Candidate sources of the 7, still to be counted distinctly:**
  - the two level-0 outputs (dead under the block tie);
  - the ≥ 2 level-0 readers (`pairReaders_two`);
  - the masks of the level-1 readers (`masks_extra`, given `HiddenTopMaskColl`);
  - successors of dead level-0 gates (the frontier lemma).
- **The distinctness obstacles:**
  - (i) a level-0 output or reader might already be in L1 (merged under the level-1 tie);
  - (ii) a mask can itself be a level-0 reader (a mask a0 ⊕ X).
  - The next step is a case split on whether the masks are level-0 readers.

The corpus test of `Hidden5Extra` is the coordinator's figure (second-tie loss ≥ 9 given K = 5 on 5,435 circuits), because the extra set equals the second-tie loss by `extra_card`. I did not run a separate test.

## Stop point: refuted block statements marked; chain profile started (2026-12-21)

- Merged main (includes BlockTen.lean, HiddenRefute.lean). Full build: "Build completed successfully (6011 jobs)."
- **Statements marked as resting on refuted ones** (old → new, reason):
  - `TopBlock2` (TopBlock.lean): OPEN → REFUTED by `CircTest.not_topBlock2` (blockTen4).
  - `blockSix2_of_topBlock2`: still proved, but its premise is refuted, so it is moot.
  - `DeadFrontierRest` (BlockTradeoffRefute.lean): OPEN → REFUTED. New `not_deadFrontierRest` in
    BlockRefuted.lean (root-imported), via `topBlock2_iff_dfr` and `not_topBlock2`.
  - `Hidden5Extra` (MidFive.lean), equivalent to `MidSeq 5`: still OPEN, now marked MOOT. Its only use,
    `topBlock2_of_midSeq`, has a refuted conclusion and refuted premises (`MidSeq 6`, `MidSeq 7`).
    Not checked whether a variant of blockTen4 or hid5 refutes `MidSeq 5` itself.
- **Chain profile (unfinished):** test file SortVsCheck/Tests/ChainProfile.lean, not root-imported, `#eval` only.
  - Done: blockTen4 at every value vector. Class counts after tying levels 0, 1, 2 are
    36 → 32 → 26 → 5, so the losses are 4, 6, 21. The hidden cost shows up at the last tie,
    where the masks are bottom-level inputs (a3, b3).
  - Widths checked with `isSorter`: blockTen4 4, blockTen4p 4, hid5 5, topFour3 3, astraFourFive 4,
    deepFive4 4, topFive4 4, nonTopFive18 3, careFive22 3.
  - Still broken: the final `#eval` over all circuits has a type error in the pattern match, so it does
    not run yet. The profiles for the other circuits are not measured.
- Not started: the amortised "hiding is expensive" lemma (task 3).
- The Fin9 kernel-check helper was stopped before it finished. Nothing from it was merged.
