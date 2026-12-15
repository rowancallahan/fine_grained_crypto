# Strategy 2: Lemma O applied to every top threshold (and twice)

Scripts (data/twokey/): `strat2_lemmaO.py` (per family: R u X, kill_c, extras, Lemma-O sets, closure to depth 1/2/inf; loads kf, machine, blockzero formats),
`strat2_coinc.py` (coincidence statistics), `strat2_mid.py` (mid thresholds: abs / neutral / X / new terminals), `strat2_chain.py` (function-level feasibility of reader-only gates).
Notation as in k8 PROOF.md: Q_c = {all n tops = c}; D_c = dying classes; R = classes whose canonical gate reads a top literal (atom or alias); X = thr_1..thr_n;
"extra" = D_c \ (R u X).  Goal quantity E := sum_c |D_c \ (R u X)|; want E >= f(n).  "LO" = set of Lemma-O inputs of the n threshold gates.

## 1. Result in one line
Lemma O on the n top outputs does NOT give f(n) > 0 as a stand-alone lemma (counterexamples at n = 3 in real families, all LO inputs land in R).  It gives f(n) >= 2*(#mid XOR-reader thresholds) rigorously,
data-wise ~ n (natural networks) or 2n (masked), and the failing step is identified (section 5).

## 2. Data (checked 0 violations: every Lemma-O input lies in D_c, 62 families; kill_c >= |R u X| everywhere)
| family | n | sum_c |LO_c \ (R u X)| (distinct (side,class)) | note |
|---|---|---|---|
| machine/ls/hls n=3 (machine_sort_3_3, ls_3_3_s1/s2, hls_3_3) | 3 | **0** | all 5 LO inputs in R (readers) -> no extra from Lemma O |
| machine sort w=1, n=4,5,6,8,12,16 | | 4,5,5,11,14,19 | comparator networks, grows ~ n |
| machine sort w=2, n=4,6,8 | | 5,5,11 | same as w=1 |
| annealed / best n=4 (best_4_3, ls_4_3) | 4 | 6, 4 | 8 incidences, up to 2 gates share an input |
| adversarial adv_4_2_0 | 4 | 8 | |
| blockzero masked fam_4_7_1, fam_5_9_1, sorter_4_3_1, sorter_3_3_* | 4,5,4,3 | 8,10,8,6 = 2n | side 0 thin: kill = 2n = |R u X|, LO empty on side 0; all n gates AND-type active on side 1, 2n distinct new inputs on side 1 (kill_1 = 33,54,31,27) |
Coincidences (strat2_coinc.py): total incidences = 2n (two inputs per gate, one side each for AND-type); max multiplicity of a new input 2 (best_4_3, sort_6_1, sort_12_1), else 1;
inputs in X occur (sort_5: 3, sort_16: 12 of 32 incidences) and in R (n=3: all).  So all three coincidence types occur; "distinct new" is 2n only in masked families.
Closure (apply the rule again to forced-constant members, XOR: if an input image is constant both die): closure depth 1/2/inf of forced classes outside R u X is e.g. 6/12/12 (hunt_top_3_3), 8/16/16 (fam_4_7_1), but 0/0/0 on n=3 minimal sorters: iterating does not rescue the counterexamples.

## 3. What is proved (paper, matches data)
Setting: thr_k is a function of the tops only (k = 1..n); n >= 3.
**(O) Lemma O, all gate types** (k8).  g_k = op(p,q) non-reader: AND-type: p,q constant on Q_c* for the side c* where g_k takes its rare value (exactly one side, since thr_k(Q_0) != thr_k(Q_1)); XOR-type: p|Q_c = +-q|Q_c both c, so if either image is constant both die, else the later dies on both sides.
For a reader g_k = op(+-t, w): AND-type: w constant on Q_c* when the literal passes at c*; XOR: w = thr_k + t + const exactly.
**(P1) Cofactor lemma.**  For 2 <= k <= n-1 no thr_k has an AND-type reader canonical gate (an AND/OR reader has a constant cofactor in t, but thr_k|t=0 = thr_k(T\t) and thr_k|t=1 = thr_{k-1}(T\t) are non-constant).  So mid readers are XOR readers.
**(P2) Two absorbing readers.**  If g_k = G(p,q) is AND-type, p and q readers of tops a, b whose literal at c* *absorbs* (p = const at Q_c* for free), then setting a,b := c* makes thr_k constant: thr_{k-2}(T\{a,b}) (c*=1) or thr_k(T\{a,b}) (c*=0) is constant, so k <= 2 resp. k >= n-1 (same top: k=1 resp. n).  Absorbing reader + X input: restricting the reader's top to c* gives thr_k|t=c* = thr_i|t=c* hence i = k, impossible (thr_k is not its own input).  So for 3 <= k <= n-2 an AND-type g_k has an input that is not an absorbing reader and not in X: it is a new member or a *neutral/XOR reader* (whose other input w is forced constant on Q_c*).
 Explicit all-R representations exist at the ends: thr_{n-1} = OR(t_j & thr_{n-2}(T\j), t_l & thr_{n-2}(T\l)), thr_2 = AND(t_j | thr_2(T\j), t_l | thr_1(T\{j,l})), thr_1 = OR(t, w), thr_n = AND(t,w) -- all inputs absorbing readers.  Hence thresholds 1,2,n-1,n contribute nothing: f(3) from Lemma O is 0 (n=3: the three gates have inputs in R, data above) and f(4) = 0 from Lemma O is possible at function level (thr_2 = AND(t1 | MAJ(t2,t3,t4), t2 | OR(t3,t4)), thr_3 dual).
**(P3) XOR readers give private extras (PROVED).**  If thr_k (2 <= k <= n-1) has an XOR-reader canonical gate then w = thr_k + t + c is a top-only member, constant on Q_c for BOTH c, not in X; an AND-type reader w is impossible by the cofactor argument (thr_{k or k-1}(T\t') is not a literal for n >= 3), so w is a non-reader or an XOR reader w = t' + w', w' = thr_k + t + t' + c, and the chain peels distinct tops and ends in a non-reader member u_k = thr_k + parity(S_k) + c outside R u X, lying in D_0 and D_1.  u_k != u_j (as classes) for k != j (n >= 3): else thr_k + thr_j (an interval indicator, symmetric, not constant) = parity of S_kDelta S_j, which is symmetric only for the empty set (contradiction: constant) or all tops (odd-weight indicator, not an interval).  So
   **E >= 2 * #{k : 2 <= k <= n-1, g_k is an XOR reader}.**  (Matches `best_*`/`plain_*` with 'xor' types: 3 new per side at n = 4.)
**(P4) Sub-claim for thin side (conjectural)**  If side 0 is thin (D_0 = R u X) then every Lemma-O input lies in R u X on side 0, so all AND-type thresholds must have c* = 1, and by data the 2n inputs are distinct and new.  Not proved: p in R and constant on Q_1 is not excluded (absorbing readers) -- see 5.

## 4. Handling the three kinds of coincidence (what the argument does / does not do)
* Input is another output (X): kills nothing new; by (P2) it can only pair with a neutral/new input (X + absorbing is impossible), so a gate with one X input still has its other input outside {abs, X}.  Data: sort_16: 12 of 32 incidences.
* Input is a reader (R): absorbing -> dead end (nothing); neutral/XOR -> Lemma U says its other input w is constant on Q_c*, follow the chain; (P3)+(P2) show the chain ends in a new member or in an absorbing reader whose *polarity* is forbidden by the cofactor of f at the chain tops -- but see 5.
* Shared inputs: multiplicity <= 2 observed; sharing cannot be excluded at paper level (one u could feed several G_k(u, r_k)).

## 5. Precise failing step
The deaths that Lemma O forces are real, but all of them can be absorbed by R u X when the chain terminals are *alive*: function-level feasibility (strat2_chain.py, n = 5, 6, every 2 <= k <= n-1, depth 1 and 2) finds, for each mid k, gates thr_k = G(p,q) with p = op(t, z_p), q = op(t', z_q) both readers and z_p, z_q **free (both values allowed) on Q_1**: i.e. z_p, z_q may be non-constant on Q_c*, hence alive, hence in no D_c.  So there is no cofactor/Lemma-O obstruction to "every input of every thr gate is a reader (or X) whose other input is an alive mask".  The proof would need an independent argument that such alive masks cannot be constructed without a further member in D_c \ (R u X) (e.g. the mask z_p = f + t + ... must be computed earlier than g_k, agrees with the top-only function thr_k + t + q off the all-c* point, and is alive only through a lows-term gated by AND of all tops -- a member equal to thr_n or one of its readers).  That is exactly the thin doubly masked gap of notes section 13; Lemma O does not touch it.
On thin side 0 + the other side the data show 2n; the unproved implication is "thin on side 0 => the n gates are AND-type active on side 1 with distinct new inputs" (P4).

## 6. Verdict for the goal kill(0)+kill(1) >= 2|R u X| + f(n)
* Proved: f(n) >= 2 * #(mid XOR-reader thresholds) (P3); f from AND/OR gates only for 3 <= k <= n-2 conditional on neutral/XOR chains ending in new members (P2 gives only "not both absorbing").
* Disproved as stand-alone: f(3) = 0 from Lemma O (5 real families), and no cofactor obstruction at n >= 4 (function-level all-reader representations for k in {1,2,n-1,n}; for mid k only with alive masks).
* Open: alive-mask constructibility (section 5).  Empirical f(n) from LO: 2n masked; ~n natural (4,5,5,11,14,19 at n=4,5,6,8,12,16); min 0 at n=3.
