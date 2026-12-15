# Cell (3,3): Lemma L7 for the top layer, n = 3 (paper proof attempt)

STATUS. A complete case analysis on paper, NOT formalised, NOT peer-checked. It rests on two Lean results used as black boxes
(`ManyKey.claim`, base case k = 0, i.e. `last_two` plus `low_dep/low_nonsym`; and the `Fac`/`exists_nonfac` machinery of `Threshold52`)
and on the symmetry c = 0 <-> c = 1 (not in Lean). Every intermediate claim was tested numerically on 33 sorter families
plus 69 masked-builder sorters (`hunt.md`); no violation. Nothing here has been run through Lean.

THEOREM T (n = 3, any width w' >= 2). Let S be an SL family containing the outputs of a 3-key sorter F of w'-bit keys. Then for some
c in {0,1}, with rho = Z(0,c) (all three most-significant bits := c),  N(S) - N(S|rho) >= 7 = 2n+1, and S|rho contains a (w'-1)-bit sorter.
Since T needs only w' >= 2 it gives L7 at w' = 2 and w' = 3 (top layer j = 0 always works; no switch of layer is needed).

----------------------------------------------------------------------------------------------------------------------------------
## 0. Notation and the exact kill formula

* Tops T = {a,b,z} = the three MSB variables (below, c is always a constant in {0,1}); lows = all other variables. Q_c = subcube {all tops = c} (all lows free). rho_c = restriction to Q_c.
* S is an SL family = a sequence of members, each `op(p,q)` of two WIRES (atoms, or earlier members, possibly trivial ones); fix for every
  member one derivation (its canonical gate; the derivation order is the canonical order). A wire is a LITERAL if its function is +-x_v (atom or
  trivial member: free alias) or constant. N counts non-trivial members up to complement.
* Exact formula. Image of a member = its restriction to Q_c (class up to complement). A member is NEW if its image is non-trivial and differs from the
  images of all earlier members. Then N(S|rho_c) = #new members and
      kill_c := N(S) - N(S|rho_c) = |D_c|,   D_c = { members with trivial image or image equal (up to ~) to the image of an earlier member }.
  Same formula for any restriction (e.g. a single variable).
* X = {A3, M3, O3} = the top-bit output classes (AND, MAJ, OR of the tops); a_0 := A3, a_1 := O3. They are distinct, non-trivial, each depends on all three tops, and
  X in D_c for both c (constant on Q_c).
* R_t (t in T) = members whose canonical gate has an input wire that is a literal +-t. R = union R_t. C(c) = members constant on Q_c (so C(c) in D_c).
* r_t = first (canonical order) member of R_t ("first reader"). Basic facts:
  (B1) every non-trivial member before r_t is independent of t (by induction on the derivation; a literal +-t input is what makes a gate a reader).
  (B2) the other input v of r_t = op(+-t, v) is independent of t.
  (B3) a reader h = op(+-t, w) has image in {const, +-image(w)} under t := const or under rho_c; w is earlier, so h is not new: **R in D_c** and, for a single
       variable, kill(t := c) >= |R_t u {a_c}| (a_c is constant under t := c).   [= Lemma 1 of data/layermenu/WHY.md, single-variable form.]
  (B4) the first reader g1 over all tops is not in X: its inputs are +-t and a wire v earlier than every reader, so v is T-free or a literal, and g1 depends on <= 2 tops.
  (B5) s + o is not independent of s for o in X (A3: s xor s*s2*s3 = s & ~(s2 s3); M3: flipping s flips s xor M3 exactly when s2 = s3; O3 similar).

## 1. Black boxes

(L-II) [ManyKey.claim, k = 0] For every top t and c = 0:  N(S|_{t:=0}) - N(S|rho_0) >= 4. (Remaining two tops are fixed; uses AND/OR of the two free tops,
a non-symmetric member, and the second output bit; needs w' >= 2.) Hypotheses are those of `layer` (family contains the sorter outputs as wires) and the lemma
is proved for an arbitrary free pair. For c = 1: apply it to S o (complement of all inputs), which is an SL family (close under complement, N unchanged) containing the
outputs of the order-reversed sorter; a_0 <-> a_1. TO BE CHECKED IN LEAN: the pair is arbitrary in `claim` (it is: `last_two` takes x,y arbitrary, `layer` only picks t from `step2`).

(L-Fac) [Threshold52.core machinery] For a single top t and a member g = op(+-t, q) (q independent of t) put E_g = {x : g(t=0,x) = g(t=1,x)} and call f Fac_g iff
f(0,x) = f(1,x) for all x in E_g. Fac_g is closed under every binary op, g is Fac_g, constants and literals other than +-t are Fac_g, +-t is not Fac_g if E_g != empty.
For a pure two-top reader g = G(x,y) use instead Fac_{x,y,G} (depends on x,y only through G); `exists_nonfac` gives a non-Fac member among {OR3, M3}.

## 2. Theorem B (a reader count gives 7)

Claim B. If for some t in T and c in {0,1}:  |R_t u {a_c}| >= 3, then kill(Z(0,c)) >= 7.
Proof. kill(t:=c) >= |R_t u {a_c}| >= 3 by (B3); then (L-II) (dual for c = 1) adds >= 4. QED

Let THETA be the complement: for all t and both c, |R_t u {a_c}| <= 2. (Everything below is under THETA.)

### 2.1 Structure under THETA
(S1) Every t has |R_t| >= 1 (X depends on t). By (B4) g1 is not in X. If |R_t| = 2 then a_0, a_1 in R_t, i.e. R_t = {A3,O3}; |R_t| >= 3 is excluded. Hence for t1 (read by g1): R_t1 = {g1}.
(S2) Singleton R_t = {r_t} forces r_t to be an XOR-type gate, r_t = +-t xor v_t, and r_t not in X.
   Proof. Suppose r_t = op(+-t,q) is AND-type (one or three 1s). Then E_g = {q^beta = 0} (resp. 1) is non-empty because q is non-constant. Take x in E_g; the pair of tops
   (b,c) of x lies in one of Delta_A = {11}, Delta_O = {00}, Delta_M = {01,10}, which cover all four pairs, so the corresponding output f in X has f(0,x) != f(1,x): non-Fac_g. The first
   non-Fac_g member g* has an input that is a non-Fac_g wire, hence a literal +-t (B1: all earlier members are Fac_g), so g* in R_t, g* != r_t (r_t is Fac_g). So |R_t| >= 2. Contradiction.
   If r_t were in X and XOR: A3 = +-t xor v with v independent of t is impossible by (B5). QED
(S3) No class reads two top literals (a "pure 2-top reader" g = G(x,y)). Proof. g in R_x n R_y and g not in X, so by (S1) R_x = R_y = {g}. By (L-Fac) with (x,y,G) the first non-Fac_{x,y,G}
   member g* reads +-x or +-y and g* != g (g is Fac): contradiction with R_x = R_y = {g}. QED   [uses three tops: exists_nonfac, and "A3 is not 2-variable"]
(S4) At most one top is an AO-top (R_t = {A3,O3}). Proof. Two AO-tops t,t' would make A3 read both literals, so A3 would be a 2-variable function. QED
So: THETA0 = all three tops have a singleton XOR-type first reader r_a, r_b, r_c, pairwise distinct (S3), none in X: |X u R| = 6.
    THETA1 = exactly one AO-top t0 (R_t0 = {A3,O3}), the other two have singleton XOR readers r', r'' distinct, not in X: |X u {r',r''}| = 5.

## 3. Two lemmas on output gates and on masks

Lemma O (output gates). Let o be a member of X or any pure member whose canonical gate is op(p,q), neither p nor q a top literal; let o' in {o, ~o} be the function the gate computes.
 (O-and) op AND-type (output 1 iff p = x0, q = y0): p, q are constant on {o' = 1}. op OR-type: constant on {o' = 0}. If o'(Q_c) = 1 (AND) resp. 0 (OR) for some c, then p and q are constant on Q_c,
         so they are non-trivial members (a low literal is not constant on Q_c) lying in C(c) in D_c. For o in X: o'(Q_0) = 0, o'(Q_1) = 1 (or the complement), so such a c exists.
 (O-xor) op XOR-type: o'|Q_c is constant for both c, hence p|Q_c = +-q|Q_c for both c. So if both are members, the LATER one is not new; if one input is a low literal, the member input has a trivial image. In every case a
         member input u (the later one) lies in D_c for BOTH c.
 
Lemma U (unmasking). In THETA, if a first reader r_s lies in C(c) then C(c) contains a member outside X u R.
  Proof. r_s = +-s xor v_s, v_s independent of s (B2). r_s constant on Q_c  ==>  v_s constant on Q_c. v_s is not a constant (r_s non-trivial), not a low literal (non-constant on Q_c), not a top literal s'
  (then r_s reads two tops, S3). So v_s is a member in C(c), not in X (X depends on s), and either not in R (done) or v_s = r_{s'} for an EARLIER first reader r_{s'} in C(c): recurse. The recursion ends at the first
  reader overall: its v is T-free; a T-free member constant on Q_c is constant everywhere, i.e. trivial. So some v_s lies outside X u R. QED

## 4. THETA0  (all tops hidden behind XOR readers)  ==> kill_c >= 7

Let o* be the first member of X (canonical order), o* = op(p,q), p, q not in X. Neither input is a top literal (else o* in R_s = {r_s}, but r_s not in X).
* op AND/OR-type. By (O-and) there is c* with p, q non-trivial members in C(c*), not in X. If p is not in R it is a 7th element of D_{c*} (|X u R| = 6). If p = r_s then Lemma U gives a member
  of C(c*) outside X u R. Either way |D_{c*}| >= 7.
* op XOR-type. By (O-xor) a member u (the later input) lies in D_c for both c, u not in X (o* is first). Claim u not in R: if u = r_s, the other input w is earlier than r_s (or a literal), hence independent of s
  (B1; a literal alias of +-s would give o* = v_s, but v_s is independent of s and o* is not). Then s xor o* = v_s xor w xor const would be independent of s, contradicting (B5). So u is a 7th element of D_c for both c.
(op cannot be a copy/constant: then o* would equal an earlier class.)  QED

## 5. THETA1  (one AO-top)  ==> kill_c >= 7 for some c

Let f1 in {A3,O3} be the first reader of t0, f1 = op(+-t0, w). It is AND/OR-type (XOR would make w = f1 xor t0 xor const depend on t0, but w is earlier than the first reader, B1/B2). Comparing the two cofactors
on t0 = 0, 1 (the polarity cases other than the consistent one give a constant or a literal), w = +-AND2(t',t'') (f1 = A3) or +-OR2(t',t'') (f1 = O3): a PURE two-top member q, depending exactly on t',t'', not in X.
q is not in R (q = r_s would give v_s = q xor s xor const, dependent on s), and q in C(c) in D_c for both c. So D_c contains X, r', r'', q: six distinct members. Apply Lemma O to q (neither input a top literal: q not in R):
* q's gate XOR-type: the later input u lies in D_c for both c, u != q. u not in R (as in section 4, using s xor q(s,s2) = s & ~s2 or ~s & s2, which depends on s); A3, O3 come after f1 which comes after q, so u in X forces u = M3, and then the other input w also has
  a constant image (w|Q_c = +-M3|Q_c), w member in C(c) outside X; then w not in R gives a 7th element, w in R gives one by Lemma U.
* q's gate AND/OR-type: q'(Q_0) != q'(Q_1) (q is +-AND2 or +-OR2), so there is a c with both inputs in C(c); at most one of them is M3, the other (call p) is a member outside X u {q}; p not in R gives a 7th
  element, p in R gives one by Lemma U.  QED

## 6. Conclusion

THETA (sections 4,5) or its complement (Claim B) gives some c with kill(Z(0,c)) >= 7. This is T. For a layer-by-layer bound this gives, for n = 3 and w' >= 2,
N(S) >= N(S|Z(0,c)) + 7 with S|Z(0,c) a family containing a (w'-1)-bit sorter, hence, applying T at w' = 3 and then w' = 2 and the proved base N(3,1) >= 6: 7 + 7 + 6 = 20 for the cell (3,3).

## 7. What is proved, what is conjectured, what must be checked

PROVED ON PAPER (modulo the checks below): (B1)-(B5), Claim B, (S1)-(S4), Lemma O, Lemma U, sections 4 and 5.
CHECK 1 (Lean transport). (L-II) for an arbitrary pair and for c = 1 by symmetry. (L-Fac) with extra low variables: `exists_nonfac` only involves the three top coordinates; `Fac` is defined pointwise so lows are inert.
CHECK 2. The exact formula kill = |D_c| (canonical order, class up to complement); in Lean the Finset `drop_set`/`image` formulation replaces "earlier": restate the dying sets as an explicit antichain (the sets used are: readers, X, C(c), later XOR input).
CHECK 3 (untested numerically). THETA1 (an AO-top) occurs in none of the 100 families tested; the argument of section 5 is therefore not backed by an instance. It is the least checked part.
CHECK 4. (B1) assumes literal aliases (trivial members equal to +-t) are treated as atoms: a gate reading an alias IS a reader. This is how R_t is defined (and how c33.py computes `reads`).
Not used: the sum trick kill(Z(j,0)) + kill(Z(j,1)) >= 13, layers j > 0 (no argument needed).

## 8. n = 3 specific vs general (n >= 3, any w' >= 2: conjecturally kill >= 2n+1)

* Claim B: Step I (3 kills at the first fixed top) + (L-II) generalises: 3 + (2(n-3) + 4) = 2n + 1.
* (S3) needs three tops (`exists_nonfac`, A3 not 2-variable); fails for n = 2 where AND2 = G is itself an output (this is why n = 2, 5 = 2n+1, stays open).
* (S4): AND_n reads one top literal at most: fine for n >= 3.
* THETA0 count: |X| = n thresholds + n XOR readers = 2n, the first-output lemma adds the (2n+1)-th. (B5) holds for every threshold thr_k, 1 <= k <= n. Lemma O only uses o'(Q_0) != o'(Q_1) for thresholds.
* THETA1 generalises with q = pure (n-1)-variable threshold; n = 3 is what was written out.
* Consequence if it holds for all n >= 3: sorter >= (2n+1)(w-1) + 3n-4 = 2nw + n + w - 5, an improvement of w - 1 over ManyKey (2nw + n - 4). NOT checked for n >= 4.

## 9. Dead ends recorded

* Purely syntactic bound |R_j u O_j| >= 7: false in general (tight masked chains have R_j = n, O_j = n, 2n = 6 at the thin layers); only a SEMANTIC extra class (Lemma U / Lemma O) can give the 7th.
* Static counting X u P u R cannot exceed 6 (THETA0, THETA1): the 7th death is always a class of C(c) outside X u R (data: thin families have 3..55 such classes).
* "everything factors through g1 = x xor v": Fac is vacuous for XOR of a top with a non-literal v (E_g empty); this is why S2 only excludes AND/OR-type readers and the XOR case is handled by Lemma O instead.

## 10. Where the argument uses that keys still have room (note for a 2^w vs n statement)

* The only place width w' ≥ 2 enters is (L-II) = `last_two`: its hypotheses `hex` (a member not symmetric in the two free tops)
  and `hx`/`hy` (dependence after one top is fixed) are witnessed by the SECOND output bit (`IsSort.low_dep`, `low_nonsym`),
  i.e. by lower bits that can still separate two keys whose top bits tie. With w' = 1 (2^w' = 2 < n = 3) these witnesses are
  missing and the one-bit bound is 3n − 3 total, not 2n + 1 per layer.
* Sections 2–5 (THETA) use only the three top outputs (thresholds of the tops) and their dependence on all three tops; they do
  not use lower bits. So the "buckets" hook is exactly (L-II): the extra kills come from the residual still having to sort
  inside a top-bucket. At (3,2), (3,3) we have 2^w' ≥ 4 > 3 = n. Not examined: whether 2^w' > n (rather than w' ≥ 2) is the
  right condition for n ≥ 4.

## 11. What blocks an 8th kill per layer (the all-widths target: per-bit step ≥ 8 = 4(n−1) for n = 3)

Both branches of T stop at exactly 7, for identifiable reasons:
* Claim B branch: 3 (first top, readers ∪ {a_c}) + 4 (`last_two` on the remaining two tops). The 4 is the two-key-style step on
  the last two tops. The two-key lead's `TwoKeyFive` proves 5 kills for that situation except in the thin masked case
  (`TwoKeyThinMaskedOpen`); if its proof transfers to "two free tops inside a 3-key family" (the extra key only adds wires),
  Claim B gives 3 + 5 = 8. Alternatively 4 at the first top (|R_t ∪ {a_c}| ≥ 4).
* THETA branch: 6 static deaths (3 outputs + 3 XOR readers) + 1 forced by the first top output's gate. An 8th needs a second
  forced death, e.g. from the gate of the SECOND top output, or from the readers' masks v_s (Lemma U applied twice).
Data that would decide it: (i) the minimum, over families, of kill(Z(0,c)) restricted to THETA families (thin: every top read
once, by XOR) — observed ≥ 22 in 22 thin families, far above 8, but these are heuristic adversaries; (ii) a targeted search for
a THETA family where only the first top output's inputs die beyond X ∪ R (i.e. kill exactly 7 at the top layer) — if none exists
in small budgets, the "second output gate" lemma is the candidate; (iii) whether TwoKeyFive's argument uses anything special
to n = 2 (ask the two-key lead).

## 12. Does any step get easier with many keys (n) or wide keys (w)?  (user allowance: n0 ≤ ~512, w0 ≤ ~16)

* Large w: T uses only the TOP layer, so it does not exploit width at all. With w' layers available, any averaging over layers
  could help: the empirical inequality I1 (data/layermenu/WHY.md) Σ_j max_c kill(Z(j,c)) ≥ 4(n−1)·w' holds on all 37 tested
  families with slack, and a layer-averaged version of the reader/constant counting (each gate reads at most 2 variables, so
  Σ_j |R_j| is bounded below by ~nw'/2 and above by 2·size) is the natural place where width helps. Not attempted.
* Large n: T's mechanism scales as 2n + 1 per layer (Claim B: 3 + 2(n−3) + 4; THETA: 2n static + 1), while the checker's slope is
  4(n−1). The ratio (2n+1)/(4n−4) → 1/2, so this mechanism LOSES ground as n grows; it cannot by itself give separation for all n.
  Many keys would help only through a different count, e.g. averaging over the n·(n−1)/2 key pairs (each adjacent comparison
  should force ~4 deaths per layer, matching 4(n−1)): that is the statement to look for, not a refinement of T.
* So for goal 1 (all n, all w from a threshold) the T-type argument is a base-cell tool; the general machinery needs a per-layer
  kill ≈ 4(n−1), most plausibly from a per-adjacent-pair count, possibly using w large to pick a layer where each pair is "live".
