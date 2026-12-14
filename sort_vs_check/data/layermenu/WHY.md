# Why masked builders fail; what is provable about layer-menu kills

Scripts (this dir): `classify.py` (per-family classification of dying classes + I1..I5), `ineq_table.py` (worst slack over all 37 sorter-verified
families incl. opt_2_2), `cr_count.py` (sets C, R, L, closure), `collisions.py` (collision-pair types), `partial_analysis.py` (+ patched `lmadv.py`:
`STATE`, `dump_partial`, stage tracking; failing builds now write `partial/<mode>_<n>_<wp>_cap<cap>_s<seed>.json`). Outputs: `*.out`, `*.json`.
Cells are (n, w'=w+1); Z(j,c) = all n bits of layer j := c. Class = up to complement, non-trivial members only; kill = N(S) - N(S|rho).

## 1. Provable: Lemma 1 (touch + const closure)
Let rho = Z(j,c). Define
* R_j = classes having a member gate with a DIRECT input equal to a layer-j variable (readers),
* C_j(c) = classes whose function is constant on {layer j = c} (so image = const), O_j (column-j outputs) is a subset of C_j(c).

Claim: kill(Z(j,c)) >= |R_j u C_j(c)| (and the same with C replaced by gates having a const-image input: closure D*).
Proof: a reader g = op(x,u): g|rho = op(c,u|rho) in {0,1,u|rho,~u|rho}, so image(class g) = image(class of u) or trivial. Induct on the index of the reader gate
(u is earlier; its class is in R/C (then trivial or recurse), or neither). Hence all images of R u C classes are trivial or equal to an image of a class outside R u C, so
N(S|rho) <= N(S) - |R u C|. (Asserted on every item of every family in `classify.py`/`cr_count.py`; never violated.)
Consequence: c = |R_j u O_j| for any j is a valid lower bound for BOTH c; each layer-j variable needs a reader, and the n column-j outputs are const.

Data (min over families, 37 verified circuits; n,w' cells): |O_j u R_j|: (2,*) 4 = 2n, (3,*) 6 = 2n [gen_3_*: masked, R_j=3,3,4 only], (4,*) 11-12.
So this syntactic bound can be as small as 2n (masked families hide almost all readers: R_j = n), never > 2n for n<=3: it cannot give 2n+1 by itself.
The semantic bound |R_j u C_j(c)| is far better: min over ALL 6 items and all families: n=2: 4, n=3: 10, n=4: 19 (see table), vs 2n+1 = 5,7,9 and 4(n-1) = 4,8,12.

## 2. Classification of dying classes (classify.out; natural nets, local search, masked, partial)
Per Z(j,c), natural nets (best_*, plain_*): out = n, reader = 6..8, other_triv (descendants of const wires: carrier/derived) 2..18, collisions 3..15; `coll_reader` ~0
(readers die trivially, not by collision). Every comparator contributes exactly 7 (see README): t_j, h_j, p_j, min_j, max_j + 2 collisions = its const-under-rho true values.
Collision pairs (`collisions.out`): 'pure' (A xor rep depends only on layer j variables) 0..4 of ~9 in natural, 4..5 of 8 in partial masked; rest 'zeroset' (A xor rep vanishes on layer j = c, e.g. A = g&t, rep = g restricted).
Types: (i) outputs n of kill 17..35 (<=18%); (ii) readers 3..9; (iii) collisions 1..15; (iv) trivial-other 0..20 (descendants of const-image wires). No class was ever lost to anything outside these four types.
Opt (2,2) (`opt_2_2`): kills Z0 = 5,5 (out 2, reader 2/1, other 1, coll 0/1), Z1 = 7,7.

## 3. Inequalities, worst slack over the 37 families (ineq_table.out; slack = LHS-RHS, 'family' = argmin)
| ineq | (2,2) | (2,3) | (3,2) | (3,3) | (4,2) | (4,3) |
|---|---|---|---|---|---|---|
| I1 sum_j max_c kill Z(j,c) >= 4(n-1)w' | 4 (opt_2_2) | 9 | 20 (ls_3_2_s0) | 36 | 44 | 67 |
| I2 kill Z(j,0)+Z(j,1) >= 2(2n+1) for every j | **0 (opt_2_2, tight)** | 4 | 20 | 22 | 48 | 48 |
| I3 kill - |O_j u R_j| (all j,c) (>=0 proved) | 1 | 3 | 8 | 8 | 21 | 20 |
| I5 max(kill Z(0,.), kill Z(w,.)) >= 2n+1 | 2 | 2 | 11 | 14 | 26 | 26 |
| max_{j,c} kill - (2n+1) | 2 | 2 | 11 | 14 | 26 | 26 |
| max_{j,c} kill - 4(n-1) | 3 | 3 | 10 | 13 | 23 | 23 |
| min_{j,c} |R_j u C_j(c)| - 4(n-1) | 0 | 0 | 2 | 4 | 7 | 12 |
| min_j |O_j u R_j| - 2n | 0 | 0 | 0 | 0 | 3 | 4 |
| I4 sum_j |R_j| (min) | 7 | 9 | 7 | 10 | 15 | 24 |  (>= n*w' + 1 everywhere; masked gen families nearly 1 reader / variable)
No counterexample to any of I1, I2, I3, I5 among the families (all slacks >= 0); I2 and "|R u C| >= 4(n-1)" are tight at n=2 (exact optimum (2,2), `keyfix/exact22`),
so constants cannot be raised for n=2. The natural/LS families are far from tight for n>=3 (they are not minimisers of the lemma, only of max-kill), so the table says only
"no counterexample", not "tight".  Caveat: `ls_*` are local-search minimisers of max-kill, `gen_*`/`adv_*` are masked families (kill huge, but |O u R| = 2n).

## 4. Why the masked builders fail against the whole menu (partial families in `partial/`)
(a) cap=0 failures are an artefact: the xor chain P_i = P_{i-1}^v is built with allow_lost, so every item already has loss 3..6 (= readers: touch lemma, one P gate per variable)
before the first masked gate; the strict check then refuses every further lossy class ('mand failed' at the first AND).
(b) With cap 16/64 every run fails inside the FIRST comparator (keys 0,1; N = 20..30 classes at (3,2),(4,2), 76..157 at (3,3)), at `mand(~t&g)`/`h=mand(A&~B)`, when some item
counter hits the cap (16 of N=24: 65% of the classes already die under the worst Z item; `partial_analysis.out`: readers 1..7, const-image derived 0..6, collisions 5..9).
(c) Mechanism (rigorous, per masked gate). A carrier is W = T xor p with p (a xor of) pool wire(s). If the TRUE value T is constant alpha under rho=Z(j,c), W|rho = alpha xor p|rho:
the carrier collapses onto the class of its own mask wire (collision or trivial) -- unavoidable, since W is built by an xor gate whose other input IS the wire p.
For a masked AND of a,b with a|rho = 0 (absorbing), the four products W_aW_b, W_a m_b, m_aW_b, m_a m_b satisfy W_aW_b|rho = m_aW_b|rho, W_a m_b|rho = m_a m_b|rho: 2 more collisions
(for a|rho = 1 the roles of the carrier pairs differ but no pair coincides, so exactly one of c=0/1 pays the 2). True values that are constant under Z(j,c): x_{i,j} (n per layer),
and in every comparator t_j = A_j^B_j, h_j = A_j&~B_j, p_j = g&t_j, min_j, max_j (every function of the layer-j bits only, resp. its descendants), i.e. 5 const carriers plus
~2 AND-pair collisions = the 7/comparator of the natural nets, for EVERY layer j simultaneously. The mask can not help: mask masks p are pool wires, and the pool wires'
images under the same item collide pairwise when adjacent (P_i = P_{i-1} xor v: P_i|rho = P_{i-1}|rho xor c whenever v in layer j: n forced chain collisions per layer item). A column-j value must have
its mask avoid layer j (else the mask itself is a reader/collapses), and the masks of layer-j-free values are built from other layers, but those very values are constant under their own layer's item
-- so each of the w' layers charges every comparator ~7, and the n-1+ comparators (>= 4(n-1) for n=3,4 here) of any network accumulate loss >= 7*#cmp >> cap. The only escape is to have fewer const true
values per comparator than 7; masking does not change which TRUE values are const. So the builders cannot succeed with cap < ~7(#comparators) at any mask choice; it is a property
of comparator-network computation, not of a bad mask draw.

## 5. Candidate lemma (NOT proved) and what is missing
Conjecture L: for every SL family S sorting n keys of width w'>=2, for every (j,c): |R_j u C_j(c)| >= 4(n-1) (hence kill(Z(j,c)) >= 4(n-1) for ALL layers and both c, by Lemma 1).
Evidence: holds with slack >=0 in all 37 families, tight at n=2 (opt (2,2): |R u C| = 4), slack 2, 4, 7, 12 at (3,2),(3,3),(4,2),(4,3). Weaker target c = 2n+1: |R_j u C_j(c)| >= 2n+1 (n>=3 slack 3..15 over 2n+1 in all 37 families; false for n=2 where 4 < 5, so state it for n>=3, or use I2: kill(Z(j,0))+kill(Z(j,1)) >= 4n+2, tight at the (2,2) optimum, slack >=20 for n>=3).
Proof sketch (what is rigorous + the gap): by Lemma 1 it suffices to count const-on-subcube classes C_j(c) plus readers. (1) column-j outputs: n distinct nontrivial classes (j=0: thresholds T_1..T_n, distinct monotone functions; other j: n distinct sorted-column bits, needs a short argument).
(2) every layer-j variable has a reader; readers that read two layer-j variables are themselves pure (in C). So |R u O| >= n + ceil(n/2) provable-by-counting only if reader classes are distinct from outputs; this gives 1.5n, not 2n+1 (the masked families realise |R u O| = 2n exactly, n=2,3).
(3) GAP: the extra classes must come from the comparison structure: for any sorter, for each pair of adjacent output ranks (i,i+1) the function 'out_i <= out_{i+1}' / the n-1 adjacent comparisons of bit j with lower bits are const on Z(j,c) as functions 'x>y restricted to layer j equal'; the natural proof would show for each adjacent rank pair a distinct class of the form (function of the layer-j column) xor (something not involving it), i.e. 4 const classes per adjacent pair = 4(n-1). I do not have a proof that SL families must contain these classes (a lookup-style family could avoid comparators), so the lemma is open; the data suggest it is true with large slack for n>=3.
Counterexample status: no family violates I1, I2, I3, I5 or Conjecture L; the only candidate that is NOT valid is a 'purely syntactic' bound |O_j u R_j| >= 2n+1 (violated: =2n at (3,2),(3,3) masked gen families, and at n=2).
