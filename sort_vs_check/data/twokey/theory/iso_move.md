# Isolation: what is provable about the low bits of the isolated key (scripts: isomove_data.py)

Notation: S SL family (classes up to complement) containing sort(n+1 keys, w+1 bits); iota_k = top(k):=0, tops(others):=1; iota'_k = iota_k plus x_{k,j}:=0 for all j>=1 (all of key k fixed).
phi = image map on classes; kill(.) = N - #nontrivial image classes; M(.) = min valid subfamily; kill' = N - M.

## 0. Correction to the premise (A is NOT dead)
(a) Restriction lemma (true): M(iota') <= M(iota). Proof: substitute x_{k,j}:=0 in a minimum valid subfamily C of S|iota. Each member y' of the image has a gate (image of the gate of y) whose inputs are trivial or in the image family (restriction commutes with gates; trivial stays trivial); well-foundedness is preserved (same topological order); the residual outputs do not depend on x_{k,j}, so they are unchanged. Size does not increase. Hence kill'(iota') >= kill'(iota): fixing the low bits is free, and WLOG the theorem is proved for iota'.
(b) But the claim kill'(iota) >= #A + #B is NOT implied: a class in A may be needed in C (e.g. f xor f' with f,f' both depending on x_{k,j}), and under iota' it becomes a class independent of x_{k,j} that is generally still nontrivial and alive. What (a) shows is only that A-classes can be *replaced* by their iota'-images, not deleted. So A contributes nothing provable; only syntactic death (trivial / duplicate image under iota') counts, i.e. B' = kill(iota').

## 1. Provable: syntactic death under iota'
Lemma R (readers die). Let Rd = classes with a direct input literal of a fixed variable. Then kill(iota') >= |Rd union O| for O = classes whose iota'-image is trivial (e.g. output classes (r,0), r=0..n and (0,j), j=1..w).
Proof. g = op(+-x, v), x fixed: phi(g) = const or +-phi(v). If v is a literal, phi(g) is const/literal (trivial). Else follow the other input through readers (acyclic) until a non-reader u; then phi(g)=+-phi(u) or trivial. Fibre of a nontrivial image class thus contains a non-reader whenever it contains a reader, so kill = #trivial + sum(fibre-1) >= #(trivial classes) + #(readers in nontrivial fibres) >= |Rd union O|. QED.
Lemma H (Hall). For key k, bits J subset of {0..w}: |union_{j in J} R_j| >= |J| (R_j = direct readers of x_{k,j}). Proof: for fixed other inputs the sorted output determines the multiset {x_k} u others, hence x_k: outputs are injective in x_k. All dependence on x_J passes through values of the gates in U = union R_j; if |U|<|J| two distinct x_J give the same U-values, hence identical outputs. QED. So each single bit has >=1 reader, and the readers of x_{k,j} are not forced to be 2: a sole reader must be XOR-type (an AND/OR-type sole reader g=(x+a)(v+b) is constant for some Y where v+b=0, contradicting injectivity), and a gate cannot be sole reader of two bits of k. Data: readers=1 occurs (adv_*, ls_3_2_s0).
Consequence (rigorous, needs only distinctness of the n+w+1 dead output functions: tops (r,0) are distinct thresholds, (0,j) j>=1 are non-monotone min bits): kill'(iota'_k) >= |Rd union O| >= n+w+1 (O alone), and >= w+1 from readers; the union of readers and outputs can overlap, so no sum.
In the coordinator's format: IsolationSem with a=1, b=1, K=1 (loss >= (w+1)+(n+1)-1), any w0. Plus (not new) TS-A: 2n+1 from tops, independent of w.
NOT reached: a=4,b=4,K=10 (strictSeparation_of_isolation_four) and a>=5 (..._five). Open sub-claims: (i) per low bit >=2 dead classes (readers + output (0,j), overlap when the sole XOR reader is the output itself, unexcluded); (ii) second-level deaths: readers of a sole reader g=x+v map to readers of v and need not collide with existing classes, so no general >2; (iii) pre-iota' dependence gives n(w+1-j) classes depending on x_{k,j} but they survive as nontrivial images (see 0b).

## 2. Data (n,w = keys, bits; k and side 0 minimised over k; all stored n>=3, nw<=12 families: natural/ripple nets, best/bestZ, ls_*, adv_*, keyfix, hunt_top k8 cap, bz sorter_4_3_1; script isomove_data.py)
| (n,w) | min A+B | min A | min B' (=kill syn iota') | min #direct readers of a low bit | target 4w+4n-10 |
|---|---|---|---|---|---|
| 3,2 | 25 | 2 | 25 | 1 | 10 |
| 3,3 | 38 | 6 | 35 | 1 | 14 |
| 3,4 | 59 | 20 | 47 | 2 | 18 |
| 4,2 | 43 | 4 | 43 | 1 | 14 |
| 4,3 | 57 | 12 | 51 | 2 | 18 |
| 5,2 | 84 | 6 | 84 | 3 | 22 |
(5,2 only the natural net.) B' >= target everywhere with large margin (>=2.5x); A+B and B' differ little except masked families (hunt/bz: A huge, B' 284..399, still >> target). Natural nets: readers per low bit 2-3. Data supports a>=5 empirically (e.g. 3,3: 35 = 14+21), but the proof gives only a=1.
