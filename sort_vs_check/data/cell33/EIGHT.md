# Towards WidthStep 3 8 (an 8th kill per layer, n = 3)

Status legend: PROVED = Lean-checked or a short argument using only Lean-proved generic lemmas; PAPER = argued here, not formalised;
CONJ = conjecture supported by the numerics; OPEN. Nothing here is in Lean.

## 1. Numerics (menu = Z, EQx, EQv, D, Dn items of data/layermenu/lm.py; kill = N(S) - N(S|rho), exact, recomputed from scratch)

| quantity | result | file |
|---|---|---|
| min over 33 n=3 sorter families (wp 2: 20, wp 3: 13) of the BEST menu kill | **18 at wp = 2, 21 at wp = 3** (never near 7 or 8) | `eight_menu.out` |
| class-level local search minimising the max over the FULL menu (`hunt_ls.py ... all`, 240 s, 4 starts per width, results re-verified) | (3,2): 18 (N = 30); (3,3): **20** (N = 64, new, `hls_3_3_all_s25.json`), 21, 21 | `eight_ls.out`, `hls_*_all_*.json` |
| same, Z items only | 18 / 21 | `eight_ls.out` |
| top-layer-only max (previous work) | 17 (3,2), 18 (3,3) | `hunt.md` |

So the minimum best-kill found is 18 (wp = 2) and 20 (wp = 3), i.e. no family comes within a factor 2.2 of 8, and a family with best kill exactly 7 was not
found (it would refute `WidthStep 3 8` for this menu; none exists in 3 + 8 searches, so the statement looks true with a big margin; the margin makes
it plausible that a clean 8-kill argument exists but says nothing about its proof). Caveat: LS from natural starts plus 'N drift' (one run crashed on
the 6000-class cap) is a weak adversary; masked/thin families have kill >= 22.

### Sub-lemma tests (all n = 3 sorter families: 33 earlier + 43 new masked thin builds `thin_new/`)
* **R1 transfer test** (`eight_r1.py`, `eight_r1.out`): 456 instances (family, top a, c). For S' = S|a:=c, pair (p,q) = the other two tops:
  AND/OR of (p,q) are members of S' in 456/456 (images of M3,O3 for c=0 or A3,M3 for c=1); `lemma_K`'s inequality kill(t_g:=c) >= |K| holds 456/456;
  step II := kill(Z(0,c)) - kill(a:=c) is >= 5 in 456/456 (**min 8**, min 11 on the new masked builds); |K| = 3 ("thin") in 316/456, but in every one the step after
  t_g:=c kills >= 2 (unmasked). **Zero instances of the open case (|K| = 3 and masked).** (Test of "unmasked" is kill >= 2, which is implied by Lean's `not Masked`
  and suffices for 5.)
* **R2 pigeonhole test** (`eight_r2.py`, `eight_r2.out`, `eight_r2_thin_new.out`): THETA families (every |R_t u {a_c}| <= 2): 5 old + 27 new, all with X u R = 6 classes.
  In the old 5 and all inspected new ones every top output has an AND-type canonical gate with side c = 1 (all three on the same side; not tabulated for each new build), the pigeonhole side has |Ends_c \ (X u R)| >= 6 (min), |C(c) \ (X u R)| >= 3
  on any side, |D_c \ (X u R)| >= 16.  Non-THETA families: no violation of the analogous count except where an output itself reads a top literal (excluded by THETA).

## 2. R1 (Claim-B branch): does the two-key five-kill step transfer?

Setting: Claim B gives t (call it a) and c with |R_a u {a_c}| >= 3, so kill(a:=c) >= 3. Put S' = S|a:=c (an SL family), p,q the other two tops.
Then kill(Z(0,c)) = kill(a:=c) + [N(S') - N(S'|p:=c,q:=c)].  `last_two` shows the bracket is >= 4. The two-key lead shows 5 except in one case.

**What transfers (PROVED, modulo re-instantiation in Lean).** `lemma_K`, `three_le_card_KSet`, `drop_one`, `masking_dichotomy`, `first_bad` are generic in (m, S, x, y, t); `last_two`
already uses exactly their hypotheses (hm, hM, hex, hx, hy).  The only sorter-specific part of `step5_of_K4`/`step5_of_unmasked` is the supply of these five facts
(`top_data`, `lowOut_dep`, `emb_le_two`).  For a 3-key family they are supplied by what `last_two` already consumes in `ManyKey`:
AND2/OR2 of (p,q) = images of M3/O3 (c=0) or A3/M3 (c=1); hex, hx, hy from the second output bit.  Hence a generic statement (to be added next to `last_two`):

    last_two5: SL S, x != y, hm, hM, hex, hx, hy, and  (|KSet S x y g| >= 4  or  not Masked t' false (S|t:=false))  ==>  N(S|x:=0|y:=0) + 5 <= N S.

with g the first non-Sym2 gate, t the variable it reads (exactly the proofs of `step5_of_K4` / `step5_of_unmasked` with lowOut replaced by hx/hy).  Consequence (PAPER):
Claim B with `last_two5` gives kill(Z(0,c)) >= 3 + 5 = 8 whenever S' is not (thin AND masked).  Also: if |R_a u {a_c}| >= 4, then 4 + 4 = 8 with plain `last_two`, so the open case needs
|R_a u {a_c}| = 3 for every admissible (a,c).

**What is open (the transferred open case).**  S' = S|a:=c with (i) |R_a u {a_c}| = 3, (ii) KSet(S',p,q,g) has exactly 3 classes
(the images of two top outputs + g; g first non-Sym2(p,q) gate), (iii) S'|t_g:=c is Masked at t' (all non-trivial classes depend on t' only through one gate g' = op(t',h)).
This is `TwoKeyThinMaskedOpen` verbatim, for families that contain the images of a 3-key sorter's outputs instead of a 2-key sorter's.
Its two sub-cases are the same: g XOR-type (g = t xor v, v symmetric), and g AND-type with the second reader on the other variable (t_f != t_g).
Remarks (PAPER): (a) it is NOT a corollary of the two-key open case (the extra key a, with its top fixed, is still a live key: the lower outputs are t'?sort2(a',b'),z' : sort3(a',b',z') for c=0,
which does factor through g' = t' or z, so masking is not excluded by the outputs alone; it would have to be excluded by the other classes of S'). (b) A bare generic statement
(only hm,hM,hex,hx,hy) is FALSE: a family {AND, OR, g} has N = 3; the open lemma must use the sorter outputs (hence 'S contains the images of the outputs').
(c) numerically the case never occurs (0 / 456), min step II is 8, so this open case is plausibly empty; no counterexample to the two-key conjecture was found either.

**Verdict R1.**  Transfers with no change except the thin-masked case; the open case is exactly `TwoKeyThinMaskedOpen` for S|a:=c.

## 3. R2 (THETA branch): a second forced death

Recall THETA0: X (3 outputs), R = {r_a, r_b, r_z} (singleton XOR first readers r_s = +-s xor v_s, v_s independent of s), none of X reads a top literal (S3), D_c >= X u R (6) and the first output o*
gives a 7th (section 4 of PROOF.md uses only ONE input of o*).

**Candidate lemma L8 (CONJ, tested, partly sketched).** In THETA0 (and THETA1 with q added) there is c with |D_c| >= 8.  Mechanism = use BOTH inputs of o*, then the pigeonhole on the three outputs.
1. (Lemma O, PROVED) For AND/OR-type o* both inputs p,q are members of C(c*) outside X (o* is first in X); for XOR-type the later input is in D_c for both c.
2. Case p,q not in R: p,q are two distinct classes outside X u R, so |D_{c*}| >= 6 + 2 = 8.  (PAPER, immediate.)
3. Case p = r_s in R (and so v_s in C(c*), Lemma U): if the chain end e_p (follow v_s while it is a first reader constant on Q_c*) is not q (and q not in R) we again get two new classes {q, e_p}.
   Degenerate sub-shapes: (a) p = r_{s1} = s1 xor e, q = r_{s2} = s2 xor e (common mask).  Then o*|_{s3 fixed} is a point indicator of (s1,s2); but every o in X has a constant or a non-indicator
   restriction ((A3|s3=0 = 0, O3|s3=1 = 1, M3|s3=0 = AND2 but M3|s3=1 = OR2 not an indicator under the same polarity), so (a) is IMPOSSIBLE (PAPER, short check by hand).
   (b) q = v_s (o* = (+-s) & q or | q): then o* = s & q with q a PURE two-top member (o* in {A3,O3} up to complement), q not in X, q in C(0) n C(1); q's own gate reads no top literal
   (S3 + R_t singleton XOR), so q has two inputs in C(c') outside X by Lemma O, which supplies the missing class unless they coincide with R/earlier ones (the recursion descends strictly in canonical order,
   so it terminates).  This sub-case is the one that needs a clean induction (OPEN as a write-up; no instance numerically).
4. XOR-type o* and the pigeonhole: three outputs, two sides c in {0,1}, each AND/OR output has exactly one side (c with gate value 1 resp. 0 on Q_c, and o'(Q_c) constant), so some side c has >= 2 outputs
   (always true in data: all three on the same side c = 1).  Inputs of two different outputs on that side give two members of C(c); they must be outside X u R and distinct: this is the same
   bookkeeping as 3 (Ends set), tested: |Ends_c \ (X u R)| >= 6 on every THETA family.
Alternatives if L8 stalls: the masks themselves: r_s in C(c) forces v_s in C(c) (Lemma U) for each of the three tops, giving up to three chain ends; or switch layer when the top layer is thin
(on the few thin builds with per-layer data, e.g. hunt_top_3_3_top_cap4_s2, the top kill is 28/57 while other layers kill 230..594; not tested systematically, no proof).

## 4. Candidate lemma chain for 8 (target `WidthStep 3 8`)
1. Claim B (PROVED in Cell33Theta as the >= 3 first step) + generic `last_two5` => 8 unless (thin & masked)   [R1]  — formalisable: needs `last_two5` (a few lines on top of `lemma_K`, `masking_dichotomy`, `drop_one`) and the 3-key instantiation of hm,hM,hex,hx,hy that `ManyKey.claim` already builds.
2. THETA branch: L8 steps 1-3 => 8 unless the sub-shape 3(b) recursion fails; combined with 1 this covers everything except two explicit open pieces:
   (O1) thin masked S' (transferred `TwoKeyThinMaskedOpen`), only needed when Claim B holds with |R_a u {a_c}| = 3 for all admissible (a,c), and THETA fails to apply;
   (O2) the 3(b) descent / the Ends-distinctness bookkeeping for THETA0/THETA1.
3. Then `strictSeparation_three_of_step` (Lift.lean) gives StrictSeparation 3 w for all w >= 2.

## 5. Reproduce
    cd sort_vs_check/data/cell33
    python3 eight_menu.py > eight_menu.out        # best menu kill per family
    ./run_eight_ls.sh                              # local search, full menu (4 jobs, ~8 min) -> eight_ls.out, hls_*_all_*.json
    python3 eight_r1.py > eight_r1.out             # R1 transfer test; also: python3 eight_r1.py thin_new/*.json
    python3 eight_r2.py > eight_r2.out             # R2 pigeonhole/Ends test; thin_new/ = 43 masked builds from hunt_masked.py top 3 3 {8,16,30}

## 6. k2 lead, 2026-12-15: closing L8 in THETA0 when the first output o* is AND/OR-type (PAPER, not in Lean)
Notation as in PROOF.md. E(c) = members outside X ∪ R that are non-new under Z(0,c). theta0 gives |E(c)| ≥ 1 for some c; L8 needs |E(c)| ≥ 2 for some c.
o* = first member of X, AND/OR-type, with inputs p ≠ q, both earlier than o* (so not in X), both in C(c*) (Lemma O).
- (A) p, q ∉ R: E(c*) ⊇ {p, q}. Done.
- (B) p ∈ R, q ∉ R. Lemma U on p gives e ∈ C(c*) \ (X ∪ R). If e ≠ q, done.
  If e = q, the Lemma-U chain from p ends at q.
  - Chain of length ≥ 2 (p = r_s, v_s = r_{s2}, …, ending at q) is impossible.
    q is earlier than every reader in the chain (B1), so q is independent of those tops (B2). Hence o* = [s ⊕ s2 (⊕ s3) = α]·[q = β] up to polarity is invariant under flipping all chain tops together.
    But A3, M3, O3 all change under flipping two (or three) tops together at a suitable point: A3 at 11·1 vs 00·1, M3 at 11 vs 00, O3 at 00·0 vs 11·0.
  - Chain of length 1 (v_s = q): o* = [s = α']·[q = β] up to polarity. So o* ∈ {A3, O3} and q = ±AND2 or ±OR2 of the other two tops (PROOF.md section 5).
    Then q ∉ R (S3), and q is constant on Q_0 and on Q_1 with different values. So q ∈ E(c) for BOTH c.
    Apply Lemma O to q (no top-literal input):
    - AND/OR-type gate: some side c' has two inputs of q in C(c'). Each is either outside R (an element of E(c') earlier than q) or in R (Lemma U gives an element of E(c') earlier than that reader, hence earlier than q). So E(c') ⊇ {q, element earlier than q}: |E(c')| ≥ 2.
    - XOR-type gate: the later input u is non-new for both c and earlier than q.
      u ∉ R: if u = r_t then t ⊕ q would be independent of t, but t ⊕ AND2(t, t') = t ∧ ¬t' depends on t (likewise for OR2, and t = s is excluded because q is independent of s).
      So E(c) ⊇ {q, u} for both c.
    This replaces the "3(b) descent" of section 3 by one step: q itself lies in E(c) for both c, so only ONE further element is needed, on q's side.
- (C) p, q ∈ R (p = r_s, q = r_t). Lemma U ends e_p, e_q ∈ E(c*). If e_p ≠ e_q, done.
  If e_p = e_q = e: e is earlier than both readers, so it is independent of s and t, and depends only on the third top s3 and lows.
  In the direct shape (v_s = v_t = e, or v_s = r_t, v_t = e): o* (or ¬o*) restricted to a fixed value of e is a product of a literal in s and a literal in t.
  This contradicts A3 (≡ 0 at s3 = 0), O3 (≡ 1 at s3 = 1) and M3 (s ∧ t at s3 = 0 but s ∨ t at s3 = 1, so no single polarity works).
  The remaining chain shapes (through r_{s3}) reduce the same way to "o* invariant under flipping two tops", which is impossible as in (B).
Status: (A), (B) and (C) together close L8 in THETA0 for AND/OR-type o*, on paper. Remaining open:
- (O2a) THETA0 with XOR-type o*;
- (O2b) THETA1;
- (O1) thin masked.
Not checked by a second reader and not in Lean. The case (C) chain enumeration is the least careful part.

## 7. k2 lead: THETA0 with XOR-type o* (PAPER sketch, partial)
o* = u ⊕ W' ⊕ k' (Lemma O-xor). u is earlier than o*, u ∉ X ∪ R (theta0), and u is non-new for both c.
- If u ∈ C(c) for some c: W' is a member jw in C(c), earlier than u. Then jw (if ∉ R), or its Lemma-U element (if jw ∈ R), together with u gives |E(c)| ≥ 2.
- Otherwise u is non-constant on both Q_c. Then ANY member of C(c) \ (X ∪ R) differs from u, so a second element comes from any of the following:
  - a reader in C(c) (Lemma U);
  - an AND/OR-type X output with an input outside X. Its inputs cannot both be in X, because no X output is a 2-input function of the other two:
    - O3 from A3, M3: compare the all-zero point with a one-top point;
    - A3 from M3, O3: compare a two-top point with the all-ones point;
    - M3 from A3, O3: compare a one-top point with a two-top point;
  - an XOR-type X output o_k whose merged input u_k lies in X. Then W'_k is constant on both cubes, so W'_k (or its Lemma-U element) lies in C(c);
  - an XOR-type X output with u_k ∉ X and u_k ≠ u.
- Remaining bad shape: the other two outputs are o_k = u ⊕ W'_k ⊕ const as well, with all W' earlier than u.
  On each Q_c the members among W', W'_2, W'_3 all have image ±u|Q_c. So two distinct member W's merge, and the later one is non-new for both c. It counts unless it is a reader.
  Open: the sub-case where these merges are readers, or the W's are low literals.

## 8. Independent check of section 6 (reviewer agent, 2026-12-15)
Verdict: the conclusion of section 6 is CORRECT, i.e. THETA0 with AND/OR-type o* gives 8. Two cases are restated so that they use only what `lemmaU` returns (some j < r, constant on Q_c, outside R ∪ X), not chain ends.
- (A) Correct as written.
- (B) p = r_s, q ∉ R. Case on v_s:
  - v_s ∉ R and v_s ≠ q: E ⊇ {v_s, q}.
  - v_s = r_{s2}: apply lemmaU to r_{s2}, giving j. If j ≠ q, done. If j = q: q is independent of s and s2 (B1/B2), so o* is invariant under flipping s and s2 together. Contradiction.
  - v_s = q: the length-1 analysis. o*' = [s=α']∧[q=β] is constant on a half-cube, so it is A3 = s∧[q=β] or O3 = s∨[q≠β], and q = ±AND2/OR2 of the other two tops.
    - Lemma O on q needs a variant allowing value xor κ c on Q_c.
    - The XOR sub-case "u ∉ R" argument is correct.
- (C) p = r_s, q = r_t with q < p. Case on (v_s, v_t), with v_s ∈ {∉R, q, r_{s3}} and v_t ∈ {∉R, r_{s3}}:
  1. both ∉ R and different: done. Equal: point-indicator contradiction for A3/M3/O3 with a fixed polarity.
  2. v_s = q: q would be ±AND2/OR2(t, s3), but q = t ⊕ v_t. Contradiction.
  3. and 4. one mask is r_{s3} and the lemmaU output equals the other mask: that mask then depends on no top and is constant on Q_c, so it is trivial. Contradiction.
  5. v_s = v_t = r_{s3}: point-indicator contradiction.
New Lean lemmas needed:
1. a LemOA variant exposing the gate equation;
2. lemmaO with value xor κ c;
3. ¬IsR ⇒ no top-literal input;
4. B1 for the wires of an earlier reader;
5. a joint flip of two tops changes every X member;
6. classification of o* = ±[s=α]∧[q=β];
7. B5 for AND2/OR2;
8. no X member is ± a point indicator in (s,t) with fixed polarity;
9. a top-independent member constant on Q_c is trivial;
10. card_eight.

## 9. k2 lead: THETA0 with XOR-type o* (PAPER, complete; replaces the open end of section 7)
Data (rest_types.py): every THETA family in the store (34) is THETA0 with o* = A3 of AND type, already proved in Lean (theta0_and_eight). THETA1 and XOR-type o* have no stored instance.
Setting: o* = u ⊕ W' ⊕ k' (LemOB). u ∉ X ∪ R, u is non-new for both c. Goal: one more Good element (non-new, ∉ X ∪ R) for some c.
1. u ∈ C(c) for some c: W' is a member in C(c), earlier than u, and ∉ X. It (or its lemmaU element) is Good at c and differs from u. Done.
2. u is non-constant on both cubes. Any Good element taken from some C(c) differs from u. Apply lemmaO to the other two outputs o_k (hnl holds by B5X and no AO).
   - LemOA: the inputs cannot both be X members, because no X output is a two-input function of the other two (check on top patterns). An input p ∉ X lies in C(c_k), so p or its lemmaU element is Good. Done.
   - LemOB with u_k ∈ X: u_k is constant on both cubes, so W'_k is a member jw in C(c). Also jw ∉ X, since o_k = X ⊕ X ⊕ const is not an X function (the pairwise XORs are [#=2], [#=1], [#∈{1,2}]). Good. Done.
   - LemOB with u_k ∉ X and u_k ≠ u: u_k ∉ R (B5X), so u_k is Good for every c. Done.
   - Remaining: all three outputs are u ⊕ W_k ⊕ const, with W_k earlier than u. On each Q_c every W_k has image ±u|Q_c.
     - The W's are pairwise distinct, since W_a = W_b would make X_a ⊕ X_b constant.
     - At most one W is a low literal, since two low literals would make X_a ⊕ X_b top-free.
     - Among member W's, a later one merges with an earlier one: nn_of_rel, for both c. If a low literal y is among them, u|Q = ±y is trivial and every member W has a trivial image.
     - Hence among the member W's, all but possibly the earliest (and with a low literal, all of them) are non-new for both c.
     - Key lemma (mixed difference): two member W's cannot both be readers. If W_a = r_s and W_b = r_t (s ≠ t), then X_a ⊕ X_b ⊕ s ⊕ t = v_s ⊕ v_t ⊕ const, with v_s independent of s and v_t independent of t. So for fixed third top and lows, the mixed second difference in (s, t) of X_a ⊕ X_b is 0. But [#=2] at s3 = 0 is s∧t (difference 1), [#=1] at s3 = 1 is ¬s∧¬t (difference 1), and [#∈{1,2}] at s3 = 0 is s∨t (difference 1).
     - So a non-new member W outside R exists. It is earlier than u, hence ∉ X, and it differs from u. Done.
So THETA0 gives 8 for every first-output type, on paper. Not refereed yet. Lean: next. Left after this: THETA1.
