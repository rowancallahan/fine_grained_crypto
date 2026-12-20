# STATUS — AND-masked last top, non-literal partner (k8 lead)

Assignment (coordinator, 2026-12-15): core argument for 3 keys at all widths w ≥ W0 — the AND-type mask on the
last top t′ with a NON-literal partner h, in the tight masked case of MuxLowerOpen (double-zero residual exactly B+1).
Literal-partner case closed: AstraMaskLiteral.lean (twoTopZeroW_and_mask_no_literal).

## Log
- Started: helper on the angle "use large width — partner depends on few low bits (sorter-preserving restriction makes it
  a literal at amortised cost) or has a large cone (extra killed class)". Results will be appended below.
- Known relevant facts from earlier k8 work: XORCONS.md (XOR consumers can both survive in non-tight families);
  ISOMASK_AND.md (agreement fails: h = [K' < max(K_i,K_t)] is consistent with all outputs); symmetry check: minimal
  families need not be symmetric under swapping two keys (3×1 comparator network (0,1),(1,2),(0,1)).

## Helper report (core-AND angle), 2026-12-15

### New proved facts (SortVsCheck/CoreAnd.lean)
- `maskedOp_nonconst`: a masked family with two distinct t-dependent nontrivial classes has a mask gate that is NOT
  constant under t := c (the "only g depends" disjunct of Masked is impossible).
- `twoTopZeroW_and_structure` (w+1 >= 2): any AND-type mask on the last top of the double-zero residual has the forced
  shape g = gamma xor (NOT t' AND (beta xor h)): live at t' = 0, constant at t' = 1. The usual multiplexer shape
  (live at t' = 1, g|0 constant) is excluded: it gives a second kill (the first reader of g collapses at t' = 0).
  The partner h is a nontrivial member of the family, independent of t', and (beta xor h) = 1 on every zero-top row where
  the singled key is strictly below another key (lastTop_and_partner_enabled).
- `muxResidualLower_two_of_cases`, `muxLowerOpen_of_cases`: MuxLowerOpen follows from
  `AndTightImpossible w` and `XorTightImpossible w` for all w (tight double-zero residual cannot be AND-masked / XOR-masked).
  These two named Props are the whole remaining content.

### What did NOT close
No extra killed class from the non-literal partner. Tight shape: U = T|t'=0 has B classes and is an optimal width-(w+1)
3-key sorter family containing h (nonliteral, h >= [k-low < max of others] after sign, e.g. OR of all bits of the other two keys
would qualify); g|0 merges with h; no other gate reads t' directly (a second reader collapses at t' = 0).
A sorter-preserving restriction making h a literal: none found (restricting a low bit column to a constant costs the
whole per-bit step, i.e. it is the induction itself, O6). Loss at t' = 1 is >= w+1 but B+1-(w+1) still exceeds any
two-key sorter bound, so the t' = 1 slice gives no contradiction.

### Check of data/astra/FOURSLICES.md (outside paper), step by step
- Row table (four slices), q = y&B, r = !y&B: VERIFIED (recomputed from prefix sorting).
- d_B >= 2 + |D_B| >= 3 (B=0: q,r constant; earliest B-dependent non-q,r class reads B,q or r, becomes unary): VERIFIED.
  Needs "q, r moved to front": fine, replacing a class's derivation by the direct one keeps the class set and acyclicity.
- d_y >= 2 + |D_y| >= 3 (y=0: q const, r = B literal; a reader of y or q must exist since on B=0 the low rows 00/10 differ and r = 0): VERIFIED.
- x_B, x_y >= 1 and d >= 4 (hence N(T) >= L(w) + 4, with N(U) >= L(w) for U = joint zero image = sort(a,b,c)): VERIFIED
  (additivity d = d_i + x_i is exact for the chain T -> P_i -> U).
- Transfer "two extra fixings cost >= 3" and the L(w)+16 branch bookkeeping: read, plausible, NOT re-derived here (relies on
  Cell35Bridge two_kill, as stated).
- Tight analysis d_B = d_y = 3: D_B, D_y singletons; they differ (else for fixed lows <= 2 distinct rows, but a>b>c gives 3-4):
  VERIFIED. ERROR in wording: "at y = 1 both q and r vanish" is false, q = y&B = B at y = 1. The conclusion survives because
  q is already shown unread (a reader of q lies in D_B and D_y). r unread: VERIFIED (if G = op(B,r) is sensitive to B at y=0 and y=1
  then G = +-B, trivial; r can only be read by the B-side gate since a reader of r lies in D_B).
- Earlier gate has a control-independent partner: VERIFIED. Literal partner excluded for AND-type, w >= 2: VERIFIED
  (b = 0 or one set bit under an all-ones competitor; at w = 1 the single-bit/all-ones trick fails). This matches
  twoTopZeroW_and_mask_no_literal.
- Additional consequence found here (not in the paper): in the tight configuration the earlier gate must be nonconstant at its
  control = 0 (else its needed reader, not counted in D, adds a loss), so the AND case is the live-at-0 shape of
  twoTopZeroW_and_structure; the mux shape is excluded.

### Small-w search
- w = 1 (Five, 5 inputs): `five_sat.py` results already in data/chain27/WIDTHS.md: <= 12 UNSAT, i.e. no four-slice family
  at L+4..L+6 with L(1) = 6 (true minimum of 3x1 sorter). The tight configuration cannot occur there.
- w = 2 (8 inputs, 8 low outputs + q, r): needs a family at 14+4..14+6 = 18..20 classes (or the true sorter minimum, which
  is unknown, up to 27): beyond SAT (O8); not run. No cheap structural restriction to fit under the 2 min cap was found.

Status: reduced (two named Props + forced AND shape), not proved, not refuted.
- (later) Coordinator: check + formalise the outside helper's optimality reuse lemma (ACTIVELINEAR.md, last section: in a
  minimum SORT(3,w) family ≤ 3 non-output classes are private to the MSB outputs) and combine with
  twoTopZeroW_and_structure. Helper started (CoreReuse.lean planned).

## Reuse condition check and combination (2026-12-15, helper "reuse")

### 1. Check of "A necessary reuse condition for any optimal zero sorter" (data/astra/ACTIVELINEAR.md, last section)
Verdict: CORRECT, with one wording point. The claim holds in the N-class sense (classes up to complement, trivial ones free):
if S is SL, contains the sorter outputs, and has least N among such families, then the non-output classes that no lower output
reaches (backward trace stopping at the three MSB outputs) number at most 3.
- Clean definition. SL families are sets, so "use" is relative to a derivation. Version used: P is MSB-private in S if P has no
  output and (S \ P) \ M is a straight-line family over M as free wires (`SLo M`), M = the three MSB output functions. Every derivation
  of S yields such a P (the unmarked set), and a P of this kind lets the lower outputs and all their parents be derived without P.
- Replacement. Tops A,B,C; the MSB outputs are exactly min = (A&B)&C, med = (A&B)|((A|B)&C), max = (A|B)|C (from the rank lemma
  IsSort.top). The six gates P=A&B, Z=A|B, P&C, Z|C, Z&C, P|(Z&C) read only atoms, so are SL; the rest is replayed over them
  (`SLo` makes the replay valid; parents of marked gates are marked or MSB outputs). New non-output classes: P, Z, Z&C only, so
  N(S') <= N(S \ P) + 3 and minimality gives N(S) <= N(S \ P) + 3. MSB outputs that are atoms cost nothing (trivial).
- Wording point: the bound is on N-classes (up to complement); as a count of members of P it holds when the classes of P do not
  occur in S \ P (`reuse_classes`). A family with redundant complement duplicates can have |P| > 3 members.
- Data test (script not kept; uses data/cell33/m3lib.py): backward trace stopping at the MSB output ids, count of unmarked
  nontrivial classes not equal to any marked/output class, and an explicit replay with the six gates checked to reproduce all
  nine outputs. Replay valid on all 59 circuits in m3/ plus circuits/, machine_sort_3_{2,3}, hls_3_3_all_s25 (0 failures).
  Near-optimal circuits: machine_sort_3_2 (27 gates) 0, machine_sort_3_3 (54) 0, hls_3_2_top_s3 (29) 0, hls_3_3_all_s25 (53) 0,
  hls_3_3_top_s10 (54) 1; all <= 3. The 772-gate m3/ext and hunt circuits have 72-219 private classes, consistent with being far
  from minimum (they are padded).

### 2. Lean (SortVsCheck/CoreReuse.lean, imported in SortVsCheck.lean; no sorry, axioms propext/choice/Quot.sound only)
- l.35 `SLo B S`: straight-line over extra free wires B. l.43 `sl_union_of_slo`: SL T, B subset T, SLo B R gives SL (T union R).
- l.138 `msb_eq`: MSB outputs of a 3-key sorter are gMin, gMed, gMax of the tops. `sl_thr6`: the six gates are SL.
- l.187 `reuse_replace`: hW, P without outputs, SLo (msbSet F) ((S \ P) \ msbSet F) gives SL S' with all outputs wires and
  N S' <= N (S \ P) + 3.
- l.238 `reuse_bound`: minimum N family, then N S <= N (S \ P) + 3 for every MSB-private P.
- l.251 `reuse_classes`: if P is in S and its nontrivial classes avoid those of S \ P, P has at most 3 nontrivial classes.
- l.284 `tight_residual_minimum`: in the tight case N(twoTopZeroW S i j) = B+1, the all-tops-zero image `residualFamily S` (a family
  for the (w+1)-bit sorter lowSort F) has N = B and is minimum among SL families containing the sorter outputs, so `reuse_bound`
  applies to it.
- l.334 `TightAndPrivateForced w` (named Prop): in the tight AND-masked configuration some MSB-private P in the residual family has
  N(V \ P) + 4 <= N V. l.347 `andTightImpossible_of_forced`: TightAndPrivateForced w gives AndTightImpossible w.

### 3. Combination outcome: NOT closed
`AndTightImpossible w` for w >= W0 is reduced to the named Prop `TightAndPrivateForced w` and not proved. The residual is a
minimum family, so it can have at most 3 MSB-private classes; what would be needed is >= 4 classes of U = T|t':=0 forced private to
one bit level. The AND structure does not force any: g = gamma xor (not t' and (beta xor h)) and every t'-dependent class is
read through g, but the partner h is >= [k-low < max of the others] on the zero slice, so its cone contains classes at every bit
level and feeds g, hence the lower t'-dependent outputs; it is not private to the MSB level. Nothing else in the tight shape is
confined to one level (no other gate reads t' directly, and g|0 merges with h). So the reuse bound supplies the right
budget (3) but the forcing statement is exactly the missing content.

## k8 lead: reuse lemma merged (CoreReuse.lean)

- Claim checked: correct, with classes counted up to complement.
- Proved (build line: `Build completed successfully (5667 jobs).`; axioms [propext, Classical.choice, Quot.sound]):
  - `reuse_bound`: in a minimum family, if P has no outputs and the rest is SL over the MSB outputs, then N S ≤ N(S \ P) + 3.
  - `tight_residual_minimum`.
  - `andTightImpossible_of_forced`: `TightAndPrivateForced w → AndTightImpossible w`. This is conditional.
- OPEN: `TightAndPrivateForced w` (CoreReuse.lean l.334). Blocker: the cone of partner h reaches every level, so no gate is forced private (O1).
- Status of `MuxLowerOpen`: still open. It still needs both `AndTightImpossible` and `XorTightImpossible`.

## k8 lead: PAUSED (2026-12-16)

- Where I stopped:
  - All Lean work is pushed; the build is green at cdb66a1.
  - Merged the HYPMIN helper branch (NAND hypothesis-minimisation data, partial w=2 searches; no Lean).
  - No solver runs are active.
- Open, in order:
  1. `TightAndPrivateForced w` (CoreReuse.lean l.334). Equivalently, prove `AndTightImpossible w` directly.
  2. `XorTightImpossible w` (CoreAnd.lean).
  3. Together, 1 and 2 give `MuxLowerOpen` ⇒ `WidthStep 3 8` ⇒ separation of three keys at all widths.
- Next step: find a structural reason why the gate g that masks the last top cannot share its partner h with the rest of the family in the tight case (B + 1). The pure counting route is blocked by O1.
- Fallback route: a B + 3 step for w ≥ W0 plus `L9Small`.

## k8 lead: resumed 2026-12-20. Astra's double-zero theorems vs the AND/XOR tight cases

Merged:
- origin/main;
- origin/astra/exchange. Astra's new Lean is only on this branch, not on main.

Before building I scanned the diff for axiom, sorry, native_decide, bv_decide, #eval, initialize, IO and unsafe. Nothing was found except one comment. I rooted `AstraWinner` and the new `CoreO2` in `SortVsCheck.lean`. Before that, AstraWinner was not imported by the root.

Build: `Build completed successfully (5695 jobs).` Each of the following depends only on [propext, Classical.choice, Quot.sound]:
- `twoTopZeroW_six_minus_one`
- `muxResidual_tight_winner_interval`
- `muxResidual_two_of_small`
- `muxResidualLower_two_of_tightO2`

I checked Astra's claims against the Lean statements. They hold as stated: every double-zero residual has ≥ 6m−1 classes (m = w+1 ≥ 2, no hypotheses). At exactly 6m−1 the leading low output is a signed OR (`patternWinner_leading_or`).

### (1) Plain words: what this gives for AndTightImpossible / XorTightImpossible

**Neither is closed, and neither is reduced.** The tight case means N(T) = B+1, where B is a lower bound at width m. The new bound excludes it only when B ≤ 6m−3 (`muxResidual_two_of_small`). Every B we can prove is larger: B(m) ≥ 7m−1 from `widthStep_three_seven`, with bases 14 at m = 2 and 20 at m = 3. So the excluded range never meets a B we actually have. Tightness is consistent with the new bound for all B ≥ 6m−2. This covers both AND and XOR masks, because the bound does not look at the mask.

Why the method stops short:
- The proof gives N(T) ≥ L2(m) + m + (m−1), where L2 is the two-key family bound at width m. It adds +1 when there is no leading OR.
- With the proved L2 = 4m this is 6m−1.
- Under the conditional 5m (`TwoKeyAM0Open`) it is 7m−1. That is still < B+2 = 7m+1 for B = 7m−1.
- To reach B+2 at the target B = 8m−4 it needs L2 ≥ 6m−2. A standard mux two-key sorter uses about 5m classes. This is my estimate, not verified, so L2 cannot be that large.
- So the winner-slice counting alone stays roughly m classes short at slope 8. The missing classes are the ones that compute the 3-key comparison on the zero slice. They are invisible once a winner is fixed.

`TightAndPrivateForced` (CoreReuse) is untouched as well.

### (2) AND case in Lean

There is nothing to finish: the new theorems give no reduction specific to AND.

### (3) The single remaining gap, as one named Prop

`TightO2 w` (CoreO2.lean). It assumes a tight residual together with every proved consequence of tightness, and asks for False. The assumed facts:
- N T = B+1;
- N(zero slice) = B, so B is attained, i.e. the exact minimum at width m;
- `Mask.Masked` on the last top;
- 4m ≤ N(one slice) ≤ B − m;
- B ≥ 6m−2.

`muxResidualLower_two_of_tightO2 (hw : 1 ≤ w)` proves `TightO2 w → MuxResidualLower w 2`. It is equivalent to `AndTightImpossible w ∧ XorTightImpossible w`, via `masked_split`. The case w = 0 (width 1 → 2) is not covered by this Prop; there the base SortFamBound 3 2 14 is already proved.

What `TightO2` needs: one class that dies when the last top is set to 0, other than the masked reader g. The candidates are classes computing the comparison for the singled key k against the other two. They must depend on t′, yet the one slice gets them for free. Equivalently, show that the one-slice interval [4m, B−m] together with exactness of the zero slice forces a second death. The winner restrictions alone cannot do this; that is the O1 point above. The interval width at B = 8m−4 is 3m−4.

Dead end added: winner-slice counting caps at L2 + 2m (see OBSTACLES O1).
