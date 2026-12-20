
## any-pair tie (2026-12-20)

`SortVsCheck/PairTie.lean`: tying ANY bit pair j (a_j = b_j = 0, or = 1 via the dual family) of a
two-key sorter of width w+2 leaves the width-(w+1) sorter on the remaining bits. Proved:
`val_insertNth_le`, `embAt` (insert 0 at position j in both keys; `embAt_zero : embAt w 0 = emb0 (w+1)`),
`embAt_atom` (so `sl_cmp` applies), `sort2_embAt`, `sort2_embAt_wires`.
`TwoKeyPairSixFrom1` (open Prop): for w >= 1 some j and some tie remove >= 6 classes.
`twoKeyPairSix_of_topSix` (j = 0) and `strictSeparation_three_of_pairSix`, no sorry/axiom beyond
propext, Classical.choice, Quot.sound. So the six-step adversary may choose j depending on the family.
