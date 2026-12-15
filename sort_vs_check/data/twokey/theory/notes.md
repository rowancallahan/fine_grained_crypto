# Five kills per top layer: case tree (two keys, w+1 -> w bits)

Notation. F = SL family containing the 2w+2 outputs of sort(2,w+1). x=a0, y=b0, u=(a',b') the lower bits.
rho_c = Z(0,c) = (x,y):=(c,c).  kills = N(F) - N(F|rho).  Classes up to complement, trivial = const / literal.
Scripts (all in this directory, run with python3): `analyze.py` (per (t,c): step-1 / step-2 kills, functional top-layer kills),
`t1_kset.py` (test of Lemma K), `show.py` (dump E<2 minimal circuits and what dies), `adv_top.py` (SAT adversary, top-layer
menu only, optional "forbid classes X,P,Q"), `run_w3_*.out` (SAT logs, see section 5).

## 0. Free reductions
* (R1, paper) Monotonicity: if F0 subset F (both SL) then kills(F) >= kills(F0) (a class of F\F0 either dies/merges, +1, or survives
  as a new class, +0; it never lowers the count). So WLOG F = cone of the outputs (every gate used).
* (R2, computation, known) w=1 (keys of 2 bits, residual 2 variables): at most 5 non-trivial classes survive, so N>=10 gives kills>=5;
  the 165 minimal 9-gate circuits all have min over the four (t,c) of the top-layer total kill = 6 (`analyze.py` run, `min22` rows). So the
  claim is true for w=1 with the menu element Z(0,c) alone.

## 1. Lemma K (paper; same proof as stepA via drop_set)  -- PROVED
Let C = set of non-trivial classes of F that are functions of (x,y) alone. Always A=x&y, O=x|y are in C (outputs). The other possible
members are X=x^y (symmetric) and P=x&~y, Q=~x&y (non-symmetric). Put E = |C|-2 in {0,1,2,3}. Let g be the first non-symmetric gate
(first_bad with Sym2), g = op(+-t, v), v a symmetric wire, t in {x,y}. Then for the SAME t and either c, t:=c kills
K = C u {g}, |K| = 2 + E + [g not in {P,Q}]. (every class of C becomes trivial; g collapses onto v.)
Corollary C1. If |K| >= 4 (i.e. E+[g notin{P,Q}] >= 2) then Z(0,c) kills >= |K| + 1 >= 5 for both c  [t:=c kills |K|, then
t':=c kills >= 1 by `Mask.drop_one`; if g reads t then t is the right variable, and Z(0,c) = (t:=c) then (t':=c)].
In particular: if F contains the class x^y (very common: every ripple/prefix circuit has it), done.
Numeric (t1_kset.py): kills(t_g:=c) >= |K| on all 165 minimal circuits and ~300 ripple/prefix/random-redundant circuits w=2..4 (0 violations;
the claim is false for t != t_g, which is why t_g must be used).

Leftover ("thin top") cases:  (L0) E=0.   (L1) E=1 and C\{A,O}={g}, g in {P,Q}.
Both have |K| = 3. Minimal-circuit data: 3 of 165 circuits are thin-top (one L0 = circuit #7, two L1 = #154, #155); on them the total
Z(0,c) kill is 6 for every (t,c): (step1,step2) in {(5,1),(4,2),(3,3),(4,2)} for #7 (t=x,c=0..1; t=y,c=0..1).

## 2. Step 2 in the thin-top case (paper, uses mask lemma + sorter structure)
R = F|t:=c. Output bits of R (take t=x:=0; c=1 and t=y are mirror images): m_i = y ? a_i : lo_i, M_i = y ? b_i : hi_i (i=1..w),
min_0=0, max_0=y.  `masking_dichotomy`: step 2 >= 2 unless R is Masked at (y,c'=c): a gate G=op(y,h), h wire of R independent of y.
* XOR-type G (= y^h or complement): Thru is VACUOUS (z is determined by (G, z|y=0) since y = G^h(z|y=0)). So "R masked at y" just says
  R contains the class y^h for some wire h independent of y. No further information. (This is the docstring's masking gate.)
* AND-type G: Masked needs strictness (op(c')=id/not, else G would be the only class depending on y, impossible since the 2w outputs m_i,M_i
  depend on y), so G = ~y&h-type, and Thru applied to the output m_i gives the PROVED side condition
  {u : op(0,h(u)) = op(1,h(u))} subset {a' <= b'}  i.e.  a' > b' => h(u)=h1 (the active value); mirror for c=1: b'>a' => h=h1.
  So in the AND-type masked case h is forced to equal h1 on the whole region {a'>b'} (e.g. h = [a'>b'] works, as in ripple "swap" signals).
Neither gives a kill by itself. Also h is a wire of R = image of a wire of F; h independent of y in R, but h~ may still depend on x in F.

## 3. Thin-top, g AND-type: partial proof (paper, sketch)  -- PARTIAL
Let Fact(f) :<=> f(z)=Phi(g(z),A(z),O(z),u) (closed under gates, contains constants, so first_bad applies). For g=(x^a)&(v^b) the variables
x,y do not factor (on {v^b=0} g carries no information on which of x,y is 1 when x!=y, assuming that region meets x!=y; otherwise
every non-symmetric gate collapses already), so there is a 4th class g' notin Fact collapsing under t_f:=c for all c, with g' notin K.
If t_f = t_g this is a 4th kill in step 1, hence total >= 5 by drop_one.   OPEN: t_f != t_g. (Then A,O,g' die under t_f and A,O,g under t_g,
only 3 each; one would need the other order / identification.)

## 4. Thin-top, g XOR-type (g = t ^ v): the open core
Everything factors through g (Fact is vacuous); this is exactly the masking obstruction of the docstring: all of F can be computed from x'=x^v.
Observations (paper):
1. v is a symmetric wire; if v is independent of x,y (v=v(u)), the coordinator's Paul-type substitution is legal:
   rho_P = (x,y):=(v^c, v^c) (equal top bits, residual still contains sort(2,w) of u, v is an ordinary wire of the residual).
   Kills under rho_P: A,O -> +-v (class of v, or trivial if v is a variable) = 2, g -> constant = 1.  So 3 guaranteed, same as step 1 of Z;
   an additional kill must again come from something else, i.e. Paul does not by itself beat Z at the paper level.
2. If v depends on x,y (e.g. v = A&a1 or O^a1) rho_P is unavailable; then g = t^v with t, and symmetric v: t:=c turns g into v|t:=c, a non-trivial class
   which may or may not be outside K.
3. Candidate source of the 4th kill in step 1 is the second-order collapse seen in circuit #7: g=x&d, d=a1^b1, g9=b1^g, g10=g^g8: under x:=0
   g -> 0, so every gate reading g with a wire independent of x,y collapses to that wire or to a gate that already exists
   (g9 -> b1 trivial, g10 -> g8). Conjecture H1: if the thin-top circuit is the cone of the outputs, then under t_g := c at least one more class
   (a reader of g) collapses, i.e. step-1 kills >= 4. Reason to believe: every output other than A,O depends on x, so g (when it is not itself an output)
   has a reader; the reader g' = op(g,w) collapses unless w depends on t... NOT PROVED (g' with w depending on t,t' exists in principle).
   Numerically H1 holds on all data: step-1 kills at t_g are >=4 on all 165 minimal circuits and all ripple/prefix/random circuits tested (min 4);
   on circuit #7 the slack over K is 1 and 2 (kills 4 and 5).
Paul-type test (numerics): over the 165 minimal circuits `analyze.py` gives best functional top-layer substitution (convention B: h not free)
= 6 whenever an x,y-independent wire exists (49+3 circuits), never more than Z; so functional top-layer gains nothing at w=1.

## 5. Adversarial search at w=2 (keys of 3 bits; 6 variables)  -- RUNNING / status in run_w3_*.out
`adv_top.py 3 s 4 top T XPQ`: SAT, exactly s distinct non-trivial classes (all != X,P,Q), sorting 3-bit keys, kills(Z(0,0)), kills(Z(0,1)) <= 4.
w=1 sanity (keys of 2 bits): `adv_top.py 2 9 4 top 200 XPQ` -> UNSAT (110 s); `adv_top.py 2 9 5 top` -> SAT (a circuit with top-layer kills exactly 5,5,
and Z1 kills 7), so the bound 5 for the top layer alone is tight at w=1 on some circuits (non-thin ones), while the full menu always gives >= 6.
w=2, s=19,20,21 with XPQ forbidden (and s=19 forbidding only X): launched with 3000 s limit; result lines are in run_w3_*.out (empty file = no answer
yet when this note was committed).

## 6. Case tree and status
```
F (cone of outputs), g first non-symmetric gate, t=t_g, E=|C|-2
|- |K|=2+E+[g notin PQ] >= 4  : t:=c kills |K|, t':=c kills >=1  -> >=5            PROVED (Lemma K + drop_one); numerics ok
|- thin top (|K|=3)
   |- step 2 unmasked (masking_dichotomy)                                     -> 3+2 = 5   PROVED
   |- step 2 masked at t'
      |- g AND-type, t_f = t_g  (4th class g' in step 1)                      -> 4+1 = 5   SKETCH (section 3)
      |- g AND-type, t_f != t_g                                               OPEN
      |- g XOR-type: g=t^v
          |- v indep of x,y : Paul rho_P gives 3 only; need H1 or 2nd order   OPEN (H1 numerically true)
          |- v symmetric, depends on x,y                                       OPEN
```
Counterexamples to sub-claims: none found. Sub-claim "kills(t:=c)>=|K| for t != t_g" is FALSE (ripple xor w=2 shows t=y kills 4 with |K|=5):
use t_g.  No family with total top-layer kills <= 4 known; minimal thin-top circuits (#7,#154,#155) have 6.

## 7. Follow-up: refuting H1, the "any g" Prop, 3-bit keys
**7.1 H1 is FALSE (computer-found).** `adv_top.py 2 s 3 h1 150 XPQ` (2-bit keys, s distinct classes, all gates used, no class x^y, x&~y, ~x&y, and
every one of x:=0, x:=1, y:=0, y:=1 kills <= 3) is SAT for s=10, 11, 12 (files `h1_w1_s*.out`).  So thin-top circuits with step-1 kills EXACTLY 3
at t_g exist (they are non-minimal, which is why the 165 minimal ones never showed it).  Anatomy of the s=10 one (x=0,a1=1,y=2,b1=3):
g4=x^a1 (mask), g5=x|y, g6=a1|b1, g7=a1^b1, g8=y^b1 (second mask), g9=g4&g7, g10=x&y, g11=g8&g9, g12=g6&~g11 (=max_1), g13=g7^g12 (=min_1).
x and y are read only by A, O and one XOR mask each: DOUBLY MASKED, exactly the picture of section 4.  x:=0 kills {A,O,g4} = 3.
Step 2 (y:=0) kills 3 (not 1): the mask g8 -> b1, its READER g11=g8&g9 -> 0 (g9 restricted is a1&~b1, incompatible with b1), and g6, g12 merge.
Total Z(0,c) kills 6,7,7 (s=10,11,12); w=1 cannot violate 5 anyway (counting bound), so no contradiction with the claim, only with the
route "step 1 already gives 4".  So the proof must use steps 1 and 2 jointly: Z kills A,O,g,G (4) and one more from a reader/merge.
Remaining sub-claim H2 (what is needed): doubly masked thin top => a fifth class dies under (x,y):=(0,0).  Mechanism seen at w=1: a reader of
the second mask collapses (g11) or two classes merge (g6=g12).  Not proved; w=1 cannot test it, w=2 needed.

**7.2 "Any g" vs "first g" in `TwoKeyThinMaskedOpen`.** The two versions are equivalent in truth value (paper):
the Prop's conclusion (Z(0,false) kills >=5) depends only on S.  If S has Z(0,false) kills <= 4, apply the proved cases to the FIRST non-symmetric g
(first_bad): |K|>=4 and unmasked both give >=5, so that g is thin and masked, i.e. it satisfies the Prop's hypotheses (g collapses for both c by
first_bad) -> S refutes the Prop.  Conversely a refutation of the Prop is a family with kills <= 4.  Hence
  Prop (any g)  <=>  Prop (first g)  <=>  "every sort(2,w+2) family has Z(0,false) kills >= 5".
Verdict on the quantifier question: no extra falsity from "any g".

**7.3 Instance 3-bit keys (Prop w=1; 6 variables).** Equivalent to: no SL family containing sort(2,3) outputs has kills(Z(0,0)) <= 4.
By monotonicity (R1) it suffices to search cones, s distinct classes.  SAT (`adv_top.py 3 s 4 z0 T [forbid]`, only the item Z0=0; forbidding
XPQ resp. XQ is WLOG by 7.1/section 1 since K=3; letter M additionally restricts to the doubly-masked SHAPE: a gate reading x or y is AND/OR(x,y)
or an XOR with a lower wire; M is a restriction, so UNSAT under M is NOT a proof).  Status at commit time: see the table below.

## 8. Lemma decomposition and targeted counterexample hunts (table)
Quadrant calculus (paper, proved): write f = (f00,f01,f10,f11) in BF(u) for the four values of (x,y).  Sym2 <=> f01=f10.  Z(0,0): f -> f00.
Sorter outputs: m_i=(lo_i,a_i,b_i,lo_i), M_i=(hi_i,b_i,a_i,hi_i); A=(0,0,0,1), O=(0,1,1,1); mask X=x^h1=(h1,h1,~h1,~h1), Y=y^h2=(h2,~h2,h2,~h2).
Criterion: kills(Z(0,0)) = #{classes f in D : f00 trivial or f00 ~ f'00 for another member f'} counted as drop_set does.  In the doubly masked shape A,O,X,Y die
(X,Y merge into the wires h1,h2).  A fifth kill needs a member with f00 trivial / merging; a gate op(X-side, Y-side) has f00 = op(p00,q00) = op(h1-side, h2-side)
which is an arbitrary u-function: NOTHING forces it to die (it did at w=1 only because g11 -> a1&~b1&b1 = 0).  So the open core really needs the sorter semantics
(Delta(f)=f00^f01^f10^f11 = d_i != 0 for the outputs m_i, while Delta(X)=Delta(Y)=0: some gate must be non-affine in (x,y)), no paper proof found.

Lemmas (hypotheses = region of the hunt) and results.  "w=1" = 2-bit keys, "w=2" = 3-bit keys.  Violation = Z(0,0) kills <= 4 (w=2) / <=5 (w=1, strengthened, to see the margin).
| lemma / region | search | result |
|---|---|---|
| L0 |K|>=4 => Z kills>=5 (K = A,O,X,P,Q classes + g) | paper + Lean | PROVED |
| L1 thin top, unmasked at t' => >=5 | paper + Lean | PROVED |
| L2 doubly masked thin (XPQ forbidden, x,y read only by AND/OR(x,y) or XOR), Z(0,0)<=4 | w=1 s=9 (UNSAT trivially, counting bound >=5 for N>=10); w=2 s=19..22 | w=2: NO ANSWER in 118 s (see 8.1) |
| L2' same, strengthened "Z(0,0) kills>=6" | w=1 s=10 / 11,12 | s=10 SAT (kills 5, N=10), s=11,12 UNSAT |
| L3 singly masked (x XOR-mask, no XOR reads y) strengthened >=6 | w=1 s=10 / 11,12 | s=10 SAT(5), s=11,12 UNSAT |
| L4 AND-type thin (no XOR gate reads x or y) strengthened >=6 | w=1 s=10 / 11,12 | s=10 SAT (kills 5), s=11,12 UNSAT |
| L5 E=1 (class x&~y allowed, y&~x/X forbidden), plain and doubly masked, >=6 | w=1 | same pattern: s=10 SAT(5), s=11,12 UNSAT |
| L6 "step-1 kills >= 4 at t_g" (=H1) in regions XPQ, XPQM, XQ, XQM | w=1 s=10,11,12 | COUNTEREXAMPLES (all four single fixings kill 3) |
| L6 same, regions XPQN (AND-type), XPQaU (mixed), XQN | w=1 s=10,11,12 | TIMEOUT (118 s) - AND-type / mixed H1 undecided |
| L2,L3,L4,L5 at 3-bit keys, s=19 | w=2 | even FEASIBILITY (B=100, any sorter in the region, also with the u-part of the ripple circuit fixed) did not finish in 118 s |
8.1 Why 3-bit hunts failed: (i) pysat's cadical153 ignores interrupt(), so my earlier "3000 s" runs were never capped (and ran >15 min); (ii) with a hard 118 s cap the plain
SAT encoding cannot even synthesise a 19-gate 3-bit sorter in any region, with or without the ripple u-part (6 gates) fixed.  Needs a different method (structured
search over the few gates that touch x,y with the u-part fixed, or long cloud runs).  `run_chunk.py` (cubes by number of readers of x,y) is committed but not useful at this
speed; its --tmo is not enforced (use `timeout`).  Tools added: `adv_top.py` letters M/a/b (reader restriction), N/V/U (no XOR reader), cube/symbrk/fixed options, `hunt.py`, `hunt_all.sh`, `run2.sh`.
8.2 Data point worth keeping: at w=1 the thin-top families with N=10 have Z(0,0) kills exactly 5 = N-5 (tight), N>=11 give >=6 in every region (UNSAT of "<=5").
Candidates for Lean (precise):
 (C1) quadrant criterion: for S SL, kills(Z(0,0)) >= #{f in D-classes : f00 trivial or f00 ~ f'00, f' member, f' != f class} (reformulation of drop_set; proved).
 (C2) AND-type thin case: if no non-trivial member of S of XOR type reads x or y, then kills(Z(0,0)) >= 5.  Paper sketch in section 3 covers t_f = t_g; hunts at w=1 consistent (L4); the t_f != t_g part is the gap.
 (C3) singly masked: g = t^v XOR-type but second reader G of t' in R = AND-type (G = ~t'&h with a'>b' => h=1, proved side condition 2).  Consistent with all w=1 hunts.
 The doubly masked XOR/XOR case (L2) is the real core; no proof, no counterexample at w=2.

## 9. Restricted 3-bit hunt (lower part from known sorters, search only over x,y-dependent gates)
Exact SAT over the x,y-dependent gates with the u-only gates fixed (ripple u-part: 6 fixed, 13 free gates) did NOT terminate in 118 s even for plain
feasibility (section 8.1); fewer free gates would need a different base circuit, so the restricted space was explored by ANNEALING instead
(`ls_z.py`: s gates, genome (op,A,B), cost = 25*missing outputs + 30*kills(Z(0,0)) only; starts ripple / prefix / mux and the MASKED REWRITE of each
(X=x^h1, Y=y^h2 with h in {a1,a2,b1,b2}, x'=X^h1, y'=Y^h2 substituted for x,y; then free to mutate); `freeze=1` mutates only gates that read x,y or are
descendants, i.e. the u-part stays fixed).  Wrapped in `timeout 118`; many runs hit the cap and were recorded TIMEOUT.  Completed runs, 3-bit keys:
smallest Z(0,0) kills found = 6 (ripple-derived family with N=17 classes; prefix start: 7-8; mux/masked starts: 6-7).  Nothing <= 5, so no counterexample
to TwoKeyThinMaskedOpen at 3-bit keys in this restricted space (NOT an exhaustive statement: local search, ~10^5-10^6 evaluations per run).
Earlier unrestricted menu annealing in the repo (ls_w3_*.out) also bottoms at menu-max 6-7.

## 10. Do the k8-column lemmas (reader lemma, forced death, unmasking) close the two-key core?
Source: origin/lead/k8-column `data/cell33/PROOF.md` (n=3).  Transfer to n=2, tops {x,y}, X={A,O} = top outputs, R = members whose gate reads a top literal.
**New numerically checked fact (all-readers bound, B3).**  kills(Z(0,c)) >= |R u {A,O}| : every reader op(+-t,w) has image const or = image(w) of an earlier
member (or a literal).  This subsumes my Lemma K (which only counted 2-variable classes and g) and does not need "t_g".  Checked: 524 (circuit, c) pairs
(165 minimal 2-bit circuits, ripple/prefix/random w=2..4, the SAT families of 7.1/8), 0 violations, slack >= 1 only 9 times.
**Reader lemma for n=2** (paper).  |R u {A,O}| >= 5 => done.  The doubly masked thin top has R u {A,O} = {A,O,X,Y}, exactly 4 = 2n, the same static count as THETA0.
**Forced death, analogue of Lemma O (paper, new for n=2).**  Let o* be the first of {A,O}.  Suppose, as in the doubly masked shape, every reader other than A,O is an
XOR mask +-t^h with h independent of BOTH tops (so a mask is non-constant on Q_c = {x=y=c}, hence never in C(c)).
 (i) if o* = op(p,q) is NOT a reader (neither input a top literal): AND/OR-type => p,q constant on Q_c for the c with o*(Q_c) = the active value, so p,q are non-trivial members
     in C(c) (a low literal is not constant on Q_c), p,q not in {A,O} (earlier than o*, but o* is the first), not in {X,Y}  => a FIFTH death.  XOR-type => p|Q_c = +-q|Q_c for both c, the later
     input u dies for both c and u not in {A,O}; u = X would give A = X^w with w independent of x, contradicting x^A = x&~y depending on x (B5)  => fifth death.
 (ii) if o* is a reader (A = op(+-x,+-y) directly) but the other one o2 is not: the same argument with o2, using that o2 = op(p,q), p,q in C(c), cannot have both inputs in {A,O}
     (o2 would be a copy/constant of A) => fifth death.
 So in the shape "readers = {A,O,X,Y} (masks independent of the tops)", a fifth kill is PROVED unless BOTH A and O are computed directly as op(+-x,+-y) from the top literals.
 This is exactly where the n=3 argument has no analogue ((S3): "no class reads two top literals" is false for n=2, AND2 is itself an output).
**Unmasking lemma U** does not help: it needs a reader constant on Q_c; for XOR masks with h independent of both tops that would make h constant, i.e. the reader trivial.
**Remaining core after this section (precise):** readers(x) u readers(y) = {A,O,X,Y}, A and O both direct gates of (x,y), masks X=x^h1, Y=y^h2 with h1,h2 independent of x,y.  Then any fifth
death must come from a member that is neither an output of the top layer nor a reader; the n=3 proof has no handle there (its extra death is the first top OUTPUT's input, which here
reads literals directly).  The 2-bit SAT/hunt data (7.1, 8) lives in this region and shows kills 6-7, with the fifth/sixth deaths coming from a reader of a mask (g11 = G & g9) and from merges.
Paper caveats: (a) I assumed readers other than A,O are XOR masks with tops-independent h; the general thin case (AND-type readers, h depending on the other top) needs the
(S1)-(S4) style case analysis of PROOF.md, not redone; (b) not Lean-checked.
**Toward WidthStep 2 6 (a 6th kill).**  Static count is 4 (A,O,X,Y) + forced 5th (above) + at best one more forced death from the second output gate; PROOF.md section 11 lists the
same obstruction (7 -> 8).  Data: minimal 2-bit circuits have Z(0,c) kills 6 (all 165), the best 3-bit family found by annealing has Z(0,0)=6 (N=17), so 6 is tight for Z(0,c) alone;
a 6th kill would have to come from an adaptive restriction (choice between Z(0,0), Z(0,1), identification a0=b0:=a1, ...) rather than from one fixed Z.  No paper route found.

## 11. Amortised peel: data and candidate lemmas  (scripts: peel.py, test_amort.py, ls_peel.py, ls_peel_helpers.py)
Peel = Z(0,0), Z(1,0), ... on the successive restrictions F_j (layers < j set to 0); k_j = N(F_j) - N(F_{j+1}) (j = 0..w-2), sum_j k_j = N(F) - N(F_{w-1}).
Target to prove: SUM_{j<w-1} k_j >= 5(w-1) - c  (for all w >= w0).  Data base: 383 families (ripple/prefix/mux w=2..5, 3-bit annealed, 2-bit SAT circuits, 165 minimal,
"masked rewrite at EVERY layer" X_j=x_j^h, Y_j=y_j^h' substituted for x_j,y_j, annealed peel objectives tot/cnt/min at w=3).
**(1) Can the thin top occur at every layer?**  Reader-thin (|R u {A,O}| = 4 at layer j) occurs at EVERY peeled layer in 58 families (prefix, mux, their masked rewrites) - so the
reader count alone never forces a 5th kill - but NO family is kill-thin: per-layer kills are >= 7 in all of those, >= 6 in everything at w=3 (annealed minimum total 14 = 6+8 and 7+7),
>= 7 at w=4,5; total vs 5(w-1): w=3: 14 vs 10, w=4: 22 vs 15, w=5: 29 vs 20.  Only w=2 (2-bit keys) has layers with exactly 5 (the 8 SAT circuits with N=10, tight with the counting bound N-5).
Slack k_j - |R u {A,O}| >= 1 on all 1000+ layers; >= 2 on every layer of every w>=3 family; =1 only for the N=10 two-bit circuits.  So: a 4-kill layer was never built, a thin masked layer
(k_j = 4) is not even approached; the open core is NOT contradicted at any layer of any peel.  No family in 383 has two consecutive layers with k_j + k_{j+1} < 12.
**(2) Charging the missing 5th kill to the masks does not work as stated.**  Step "the masks h1,h2 are non-trivial members independent of the layer tops": FALSE in general: in the thin
2-bit families of 7.1 h1 = a1, h2 = b1 are LITERALS (X = x ^ a1: the usual Gray-code-like mask), so there is no member to charge.  Step "a mask member survives and cannot die unnoticed":
a surviving mask only inflates N(F_{w-1}), i.e. HELPS the bound N(F) = sum k_j + N(F_{w-1}); it never lowers a k_j.  Step "the forced extra death is a member constant on Q_c outside R u {A,O}"
(the n=3 Lemma O): FALSE for n=2 as a universal statement: in the 300 peeled layers I classified (peel.py `extra`), extra deaths outside R u {A,O} exist in all 300 layers, but a non-reader member
CONSTANT on the top subcube occurs in only 90; 180 have an extra death with literal image, 138 an extra merge, 45 layers have ONLY merges as extra deaths.  So the extra death can be a pure
merge, and the Lemma-O / unmasking route cannot be the whole story.
**Candidate lemmas (precise).**
 (AM-0, strongest, = the open core) for every layer j<w-1 of every peel: k_j >= |R_j u {A_j,O_j}| + 1.  Empirically true with slack 1 (w=2) and 2 (w>=3).
 (AM-1, pair form, enough for the amortised theorem) there is c such that for every family, sum_{j<w-1} k_j >= 5(w-1) - c.  Sufficient: "at most c layers of a peel have k_j = 4".
 (AM-2, local obstruction that would give AM-1) if k_j = 4 (the thin masked layer: D_j = {A,O,X,Y}, i.e. every other class of F_j survives injectively and non-trivially into F_{j+1}),
   then the layer-(j+1) readers satisfy |R_{j+1} u {A,O}| >= 5, or k_{j+1} >= 6.  Not testable: no k_j = 4 layer exists in the data; only searchable by a targeted construction of a thin layer.
 Mask-chain scenario to rule out for AM-2: h1_j = X_{j+1} (the mask of layer j is the reader of layer j+1) so one member is both mask and reader; this was not built.
Numerical verdict: no counterexample to AM-0/AM-1/AM-2; all three are vacuous-looking on the data because every real peel layer has >= 6-7 kills.  The charging idea needs a different carrier
than the masks; candidates: the non-reader extra death itself (present in all 300 layers, with the three kinds above) -> try to prove "extra death exists" by case analysis on its kind
(const-on-Q, literal image, merge), where the literal-image kind (180 layers) corresponds to a member f with f(x_j=y_j=0) = a lower literal, e.g. f = x ^ y ^ lit or lit & (x|y) patterns.
Annealing with peel objectives (ls_peel.py, cap 85 s, w=3): best total 14 (7+7); w=4 runs did not finish within the cap.

## 12. AM-0 at the top layer: contraction view, second-order deaths, case table  (scripts: test_so.py, peel.py)
Notation: S canonical SL family, Z = Z(0,c) (c=0 below; c=1 is the mirror), D = dying classes, K = R u {A,O} (readers of a top literal, plus the two top outputs), E = other members,
image(f) = f|Z.  Gate-elimination view (paper): S|Z is S with the members of D "contracted": a reader op(+-t,w) becomes +-w or a constant, so AM-0 says Z contracts >= 5 members.
**SL3 (second-order death; PROVED on paper, checked: 303 families, 1750 instances, 0 violations).**  Let g = op(p,q) be a member of E whose two inputs have images in {const} u {+-U} for one common
function U (U the image of an earlier member, or a literal).  Then image(g) in {const, +-U}, hence g is trivial-image or merges with the earlier class of U: g in D.
 Corollaries (SL1) g in E reading A or O dies (image(A)=image(O)=const).  (SL2) g in E reading any member with constant image dies.  (SL3') g = op(r1,r2) with r1 = op1(+-t1,w), r2 = op2(+-t2,w)
 two readers sharing their non-literal input w dies;  in the doubly masked shape: a member reading both X = x^h1 and Y = y^h2 dies when h1 = +-h2.
**No-extra-death structure (NX), PAPER.**  If D = K then: (a) every member with constant image lies in K, and is read only by members of K (SL2);  (b) for EVERY gate g in E the images of its two
inputs are distinct up to complement and non-constant (SL3);  (c) all images of E are non-trivial, pairwise distinct and distinct from the images of everything earlier.  So S|Z is isomorphic to S with
exactly the members of K contracted; N(S|Z) = N(S) - |K|.
**Affine calculus (PAPER).**  Write f = (f00,f01,f10,f11) in BF(u).  Gamma_x, Gamma_y, Gamma_0 (functions of (x,u), (y,u), u) and their XOR-combinations are affine in (x,y):
f = alpha ^ beta x ^ gamma y, Delta(f) := f00^f01^f10^f11 = 0.  The sorter outputs have Delta(m_i) = Delta(M_i) = a_i ^ b_i != 0 (m_i = (lo_i, a_i, b_i, lo_i)).  So there is a FIRST non-affine member f1 = op(p,q),
p,q affine, op AND-type, Delta(f1) = beta1*gamma2 ^ gamma1*beta2.  Its image is op(p00,q00): by SL3, in NX we need p00 != +-q00 and both non-constant.  If f1 is not a reader then f1 in E
has a forced-death trigger exactly when the images of its inputs coincide; if f1 is A or O (direct reader) nothing is forced.  This is the precise gap: AM-0 holds unless (a) A and O are the first non-affine
members (direct readers), and (b) the next non-affine member f2 in E has inputs with unrelated non-constant images.
**Case table for the forced extra death (hypotheses only in terms of shapes/images; data = every top layer of the 300+ families, kinds of extra deaths outside K):**
| kind of the death outside K | forced when (proved sub-lemma) | observed (top layer) |
|---|---|---|
| constant image | SL1/SL2: some member of E reads A, O or any constant-image member | const appears together with a merge, never alone (w>=2) |
| merge with an earlier class | SL3: inputs of some g in E have equal/complementary images | merge alone: 35 top layers; with const: 105 |
| literal image | g in E with image a lower literal (e.g. g = b1 ^ (active reader)); needs a lower literal as input | literal-only: the 165 minimal 2-bit circuits (their single extra death); NEVER at w>=3 |
 Hence at w>=3 the AM-0 extra death is const and/or merge in all data; the literal-kind is a 2-bit phenomenon (one lower bit a1,b1 available as literal masks), so AM-0 for w>=3 can be attacked with kinds {const,merge} only.
**Sub-lemmas that survived (ready to state in Lean), all about a canonical list L and Z = (upd t c) for the two tops:**
 (SL3) members g,p,q of S, g = op(p,q), g not a reader of a top literal and not AND/OR; norm(p|Z) = norm(q|Z) or p|Z constant or q|Z constant => N(S|Z) + (number of such g's) <= ... i.e. g contributes a drop_set element
        (use `drop_set` with K := K u {g}: g becomes trivial or merges with p's/q's earlier class; the class of U must be outside K).  Side condition to track: the merge target (class of U) must not itself be in the dropped set.
 (NX-const) if D = K then every constant-image member is in K and read only inside K.
 (AM-0 reduction) AM-0 holds unless: (i) A, O have no reader in E; (ii) every reader of a constant-image member is in K; (iii) every gate of E has inputs with distinct non-constant images (NX-b);
        (iv) the first non-affine member of E has unrelated input images.   Conditions (i)-(iv) are all checked true on the thin families found (they are consequences of "exactly |K| deaths").
**AM-0' (+2) and "top-layer Z(0,c) >= 6 for w >= 3": precise statements and data.**
 AM-0': for the top layer of any sort(2,w+2) family, kill(Z(0,c)) >= |K| + 2.  Data: FALSE at 2-bit keys (8 N=10 circuits with slack 1, tight with the counting bound), true with slack >= 2 on every w>=3 family
 (top layers: R+AO=4 with kills 6 [annealed N=17: extras = 1 const + 1 merge], 8 [prefix: 4 merges], 10 [ripple xor mask-rewrites: 5 const + 1 merge], R+AO=5 with kills 7, 6 with 10/12).
 So for "kills >= 6 at w>=3" one would have to force TWO deaths outside K when |K| = 4: the annealed minimiser realises them as (const, merge); the natural ones as merges.  The hypotheses that force one
 const death are SL1/SL2 (A or O read in E, or an active-AND reader read in E); a second forced merge would come from SL3 applied to the SECOND non-affine member.  Not proved.
 Note the 2-bit obstruction: at w = 2 the 8 families with slack exactly 1 are N=10 and kills = N - 5 (counting bound), so any proof of AM-0' must use w >= 3 (a lower bit beyond the first must be available).

## 13. The remaining gap in cofactor form (A,O direct; thin doubly masked; second output bits)  (scripts: m1test.py, dump.py, ls_slack.py)
**Facts about the second output bits (paper, exact).**  m_1 = (mu, a1, b1, mu), M_1 = (nu, b1, a1, nu) on (x,y) = 00,01,10,11 with mu = a1&b1, nu = a1|b1: they are functions of
(x,y,a1,b1) ONLY (the first low bit of the min of two keys is a1&b1 when the tops tie, whatever the deeper bits are).  So image(m_1) = a1&b1 and image(M_1) = a1|b1: the two top outputs of the LOWER layer.
Checked (m1test.py, 104 families w=3,4): m_1 and M_1 are never in K and never die, and neither a1&b1 nor a1|b1 is a member of S (they appear only as the images).  So "m_1 or M_1 dies" is FALSE:
the 4th/5th class of S|Z that is new is exactly the pair (a1&b1, a1|b1).  Hence the forced extra death cannot be m_1/M_1 themselves.
**Why the literals a1,b1 cause a death at 2-bit keys but not at w >= 3 (data + paper).**  In every tight 2-bit thin doubly masked circuit (dump.py on hunts2/w2_z0_B5_XPQM_s10) the masks are literals,
X = x^a1, Y = y^b1, the first non-affine E-member is f1 = X&Y with cofactors (a1&b1, ., ., .) i.e. image(f1) = h1&h2 = a1&b1 = mu = image(m_1): the output m_1 = b1^(...) then MERGES with f1
(m_1 dies, the extra death; the XPQN circuit analogously merges g12 with g8).  So at w=1 the literal masks make image(f1) = h1&h2 coincide with image(m_1) = a1&b1 -- a merge, not a literal image;
the earlier "literal-image" kind of 2-bit minimal circuits is the same phenomenon seen through g = b1 ^ (reader).  For w >= 3 masks can be any top-free wire (a2^b2, deeper chains,...), image(f1) = h1&h2 != mu in general,
the coincidence is no longer forced and the observed extra deaths are of SL2/SL3 type: in the annealed w=3 minimiser (hunts3 seed11) the extras g14 = g13 & g6 and g15 = g14 ^ g12 both read the constant-image reader
g6 = x^y (class x^y is a reader whose image under Z is constant 0): second-order deaths by SL2, not by cofactors of m_1.
**Candidate claims and their status.**
 (G1) at the top layer m_1 or M_1 dies: FALSE (104/104 survive).
 (G2) the first non-affine member f1 of E dies (image coincides with an earlier image or trivial): not generally forced; at 2-bit keys it dies exactly when the masks are the literals a1,b1 (image(f1)=mu, section above), data at w >= 3 not
      separated (dump.py shows f1 surviving in the annealed minimiser).  Open; the paper obstruction is that image(f1) = op(p00,q00) is an arbitrary function of two earlier images.
 (G3) kills(Z) - |K| >= 1 at 3-bit keys: annealing directly on the SLACK (ls_slack.py, 16 completed runs from ripple/prefix/mux starts, cap 100 s) never went below 2 (ripple 7-5=2, 7-4=3, prefix 8-4=4, mux 10-8=2): no counterexample, but the annealer does
      not leave the start's basin, so this is weak evidence.
 (G4) the cofactor identity that WOULD force a merge: if for the first non-affine member f1 = op(p,q) of E one has op(p00,q00) = +-mu-type image of an earlier member, i.e. h1 and h2 are related to a1,b1 (as at 2-bit keys).
      Forcing it for w >= 3 would require showing that the E-circuit must at some point compute a member whose 00-cofactor is a1&b1 or a1|b1 BEFORE m_1 (so that m_1 dies) -- this is false in the 104 families (a1&b1 is never a member).
**What the cofactor approach does prove (paper).**  In the gap, S|Z contains the pair (a1&b1, a1|b1) as NEW images of m_1, M_1; S itself contains neither; every E-member is a function of (X,Y,top-free wires), and
the images of the E-members under Z are the same circuit with (X,Y) := (h1,h2).  So a counterexample to AM-0 in the gap is exactly a masked E-circuit Phi(X,Y,u) = sorter(X^h1, Y^h2, u) whose functional substitution (X,Y) := (h1,h2)
loses no gate; the n=3 proof's handle (the first top OUTPUT) is absent because A,O are not read, and m_1,M_1 are provably not dying.  No contradiction derived; no counterexample found (3-bit annealing, 118 s caps).

## 14. Correction / pointer
Section 10 (forced death when the first of A,O is not a direct reader) holds on the side c* where that gate is active (one side only); see nkeys.md section 3: the adaptive form "some c" is what that route proves,
and the n >= 3 blockzero families show Z(0,0)-only statements are false there (kill = |R u X| = 2n exactly).
