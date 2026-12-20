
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
