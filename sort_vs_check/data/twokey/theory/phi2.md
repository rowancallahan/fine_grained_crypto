# phi2: rank deficits, a pure-rank measure D, Phi' attempts, degree bound   (scripts `phi2_*.py`; same 273 families as phi.md)

Run order: `phi2_run.py` (writes /tmp/phi2_run.json), `phi2_rank.py`, `phi2_dissect.py`, `phi2_dcheck.py`, `phi2_degree.py`; library `phi2_meas.py` (full-reduction mod V0, V0 = span(1, free inputs)).
(The 3 `keyfix/adv_sem_*_best` files fail to load in `phi_run.fams`-style code; they are skipped, 273 sorters remain.)

## (b) Total non-output rank r1 = Phi - nw vs (4n-6)w   (`phi2_rank.py`)
Natural nets: r1 = 2wC = (4n-6)w exactly.  Minimum of r1 over stored/annealed sorters, deficit = (4n-6)w - r1:
| (n,w) | 2,2 | 2,3 | 2,4 | 2,5 | 2,6 | 3,2 | 3,3 | 3,4 | 4,2 | 4,3 | 5,2 | 6,2 | 7,2 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| min r1 | 2 | 4 | 7 | 9 | 10 | 10 | 14 | 21 | 19 | 29 | 26 | 36 | 43 |
| (4n-6)w | 4 | 6 | 8 | 10 | 12 | 12 | 18 | 24 | 20 | 30 | 28 | 36 | 44 |
| deficit | 2 | 2 | 1 | 1 | 2 | 2 | **4** | 3 | 1 | 1 | 2 | 0 | 1 |
Yes: fewer than 2 rank per comparator per layer happens (n=3: 14 < 18 at (3,3)=50; 21 < 24 at (3,4)=72; (3,2): 10 < 12 from keystep adv_compose; n=2 minimal (2,2): r1=2 < 4).  But the deficit is bounded (<= 4 everywhere, no growth
visible with w: 2,4,3 for n=3; 2,2,1,1,2 for n=2; 1,1 for n=4), i.e. consistent with r1 >= (4n-6)w - K, K ~ 2 (n=2), 4 (n=3), 1-2 (n=4, only w<=3 tested).  (5,3) machine circuit has r1 = 52 > 42.
min of D (below) per (n,w): n=2: 4,5,8,10,11 (vs 2w = 4,6,8,10,12), n=3: 12,15,22 (vs 12,18,24), n=4: 20,30 (vs 20,30).

### Dissection (`phi2_dissect.py`, relations = linear dependencies among distinct non-output classes mod V0)
* (3,3)=50: 18 AND-type gates, 3 of them are OUTPUT classes (top-layer min/mid/max bits are AND/OR-type: g12, g36, g47), 15 non-output AND classes, rank 14 = 15 - 1.  Natural: 18 non-output AND-type, all independent.
  So of the 4 lost units of r1: **3 = one per comparator at the MSB layer** (the AND that carries rank in a natural net, p_0 = gt_0 & t_0 = gt_0, is replaced by the output class itself, which is counted in |Out|, not in rank) and
  **1 = one AND-AND relation across comparators** (g9 and g15 are equal mod V0: g15 = g18 & g9-type cross-comparator reuse; the `extra gate` of DISSECT.md).  All other relations are XOR gate = sum of ANDs (rank 0, expected).
  Phi 23 = 9 + 14 vs 27: Phi counts 9 outputs in both, so the 4 units are all rank.
* (2,w) 7w-4 sorters (N17, N24, N31): AND-type gates 6, 9, 11 (= 2w, then +... ) of which 2 are outputs; non-output ANDs 4, 7, 10 (w=3,4,5: 2w-2, 2w-1, 2w) with 0 AND-AND relations in w=3,4 and one chain relation (5,6,7 AND-triple, i.e. one dependent AND) in w=5.
  The deficit vs 2w is therefore again the MSB layer (p_0 = gt_0 & t_0 merged into an output class: 1 unit per output class that is AND-typed, here 2 -> `2w-2`), plus the saving of the lowest-bit initialisation (state s = raw wire a_{w-1}, no AND at LSB: DISSECT).
  So the mechanism is local to the extreme layers (MSB: AND becomes an output; LSB: initial carry is a wire) and cross-comparator sharing, ~ O(1) per comparator, not per layer.

## Measures tried for Phi' (`phi2_meas.py`, `phi2_run.py`)  — all computed on the same 273 families; "drop" = measure(S) - measure(image of Z(j,c) w.r.t. the residual outputs).
Definitions (classes = tables up to complement, V0 = span(1, free inputs)): N = # nontrivial classes; Phi = |Out| + rank(S_no mod V0); D = rank(ALL nontrivial classes mod V0);
Ncos = # distinct nonzero cosets mod V0 of all classes; Q1 = Phi + #{non-output classes lying in V0}; Q3 = |Out| + rank(S_no mod V0+span Out); Q2 = |Out| + # non-output cosets different from every output coset.
Natural xor net per layer drop (n=2,3,4) and  [min over (family,layer) of best-c drop | min over families of max-layer drop]:
| measure | natural per layer | n=2 | n=3 | n=4 | comments |
|---|---|---|---|---|---|
| N | 7,21,35 (=7C) | 7 ; [5, 6] | 21 ; [15, 18] | 35 ; [25, 30] | best layer of the best circuits has drop 6C, not 7C |
| Phi | 4,9,14 (=5n-6) | [3, 4] | [6, 9] | [13, 14] | phi.md |
| D | 2,6,10 (=4n-6) | [1, 2] | [3, 6] | [10, 10] | **best layer exactly 4n-6 in every family n=2,3,4** (n=5,6,7: 18, 26, 31) |
| Q1 | 5,10,16 | [4, 5] | [8, 10] | [15, 16] | tight at best layer |
| Q3 | 3,7,11 (=4n-5) | [2, 3] | [4, 7] | [11, 11] | tight at best layer |
| Ncos | 3,14,26 | [1, 2] | [6, 11] | [20, 24] | not tight, drop < n occurs (n=2) |
| Q2 | 4,14,26 | [2, 3] | [6, 11] | [20, 24] | not tight |
Mu <= N: 0 violations for every measure on all 273.
**No Phi' with Phi' = N on natural nets exists in the linear-algebra class**: XOR-type classes (t = a^b, u = a^gt, gt' = v^gt, min = a^p, max = b^p) lie in span of the others mod V0, so every rank
(of any subfamily, mod inputs and/or outputs) sees only the 2C AND classes per layer; counting cosets mod V0 identifies min = max = p (mod V0, since a, b are inputs) and u = gt, giving only 3 per comparator-layer (n=2).
Counting classes with multiplicity (= N) is trivially sound (|pi(S)| <= |S|, drop >= n) but then "5 forced XOR classes per comparator-layer" is itself the open claim: data say it is false in the sharp form
(best-layer N-drop min is 6C = 6,18,30, i.e. one XOR-type class per comparator saved at some layer in some circuit; (2,w) 7w-4 shows 7 - 1).  So the honest N-level conjecture is N-drop >= 6C at the best layer, giving N >= 6C w - K = (12n-18)w - K
(n=2: 6w; true value 7w-4).  Not provable from rank.
### D: the clean rank measure
D(S) = dim span(1, inputs, ALL gate classes) - 1 - V (= rank of all classes, outputs included, mod V0).  D <= number of AND-type gates <= N (XOR gates lie in the span of their inputs), so D is a multiplicative-complexity bound.
Restriction is EXACT: pi maps span(1,inputs,classes) onto span(1,free inputs, restricted classes), so D(image) = D(S) - rlD with rlD = dim ker(pi|U) - n >= 0 (no extra "+n": outputs are not counted separately).
Checked on all 1272 (family, j, c): identity holds, rlD >= 0 (`phi2_dcheck.py`).  The image of a sorter(n,w) family contains the sorter(n,w-1) outputs, so D_min(n,w) >= D_min(n,w-1) + min_S max_{j,c} rlD(S;j,c).
Data: min over families of max_{j,c} rlD = **2, 6, 10 = 4n-6 for n=2,3,4** (equality at natural nets; 18, 26, 31 for n=5,6,7 where only w=2,3 available), and min over ALL (family,j,c) is 1, 3, 10.
D is monotone under adding classes.  Phi is monotone/sound too; D has the cleaner K_layer (no output term, no inequality slack).

## (a) ANF degrees (`phi2_degree.py`)
Degree of output bit at layer j (0 = MSB), n keys, equals **(n-1)j + n** for the extreme keys (min and max rows), and (n-1)... for middle keys less: n=2: 2,3,4,5,6,7 (w<=6); n=3: 3,5,7,9 (w<=4), middle key 2,3,4,5; n=4: 4,7 (w<=2); n=5: 5,9.
Max degree d = (n-1)(w-1)+n = (n-1)w + 1.  (#monomials of an extreme output = (2^n-1)^w: 3^w, 7^w, 15^w, 31^w, e.g. 729 at (2,6).)
Bound: #AND >= d-1 = (n-1)w: n=2: w (true ~2w for AND count, 7w-4 gates), n=3: 2w (natural 6w ANDs).  Far below 2nw: **degree gives only (n-1)w, i.e. a (n-1)/(4n-6) fraction of the rank bound D** (1/2, 1/3, 3/10 ...).  It is a max, so it is not additive over layers;
the layer-j outputs have degree (n-1)j+n so peeling the top layer drops the degree by n-1 exactly: Z(0,c) lowers max degree from (n-1)w+1 to (n-1)(w-1)+1 (same pattern for the residual sorter), i.e. in the
induction N_AND(w) >= N_AND(w-1) + (n-1) is what degree could give per layer if iterated, which needs a degree/AND relation valid for the *family* (not just max): the lemma "restriction of the family kills >= n-1 ANDs",
which is weaker than D's 4n-6 and no easier to prove.  Per-layer iteration with "layers above free" is not canonical (outputs above are functions of the inputs, not independent variables); the clean iterated version is D.

## K_layer (open lemma) — status
Statement (D-form): for every family S (any set of Boolean functions on {0,1}^{nw} containing the nw sorter outputs, closed under nothing) there are a layer j and c in {0,1} with
rlD(S;j,c) := dim{ f in span(1, inputs, S) : f restricted to layer j := c is a combination of the remaining inputs and ... } - n >= 4n-6-K, equivalently D(S) - D(S|Z(j,c)) >= 4n-6-K.
(Phi-form: rl >= 4n-6-K for rl defined in phi.md section 2.)  Data: K = 0 for n=2,3,4 over 273 families at the best layer; every single layer fails (rlD 1, 3, 10 at n=2, 3, 4 minimum), so the (j,c) must be chosen.
Proved: rlD >= 0 (kernel contains the n elements x_v - c, subtracted off); D_min(n,w) >= D_min(n,w-1) + rl; D_min(n,w) >= multiplicative complexity MC(n,w)-type bound is trivial the other way (D <= MC).
Partial / not proved: (i) rl counts ranks, so the class-kill count (>= 2n+1 per layer, proved elsewhere) is not enough, only independent AND-type dying members count; (ii) the cascade (members reading a dying carry) needs
2n-3 independent ANDs per layer in a natural net, but annealed circuits show O(1) per comparator can be saved at the MSB/LSB layers and by cross-comparator sharing; K must absorb that: observed K <= 4 (n=3), <= 2 (n=2), <= 1 (n=4, w<=3).
Not tested: n >= 4 with w >= 4, and n >= 5 beyond w=3 (stored circuits are machine-best, not rank-optimal families).  Suggested next test: anneal directly for minimal r1 or D (not N) at (3,3), (3,4), (4,3), (4,4).
