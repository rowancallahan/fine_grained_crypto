# K_layer: function-level bound and annealing (scripts kl_out.py, kl_anneal.py)

## Task 1: output set alone (kl_out.py, exhaustive truth tables, 2^(nw) <= 2^20)
D_out = (n-1)w exactly; drop_out(j,c) = **n-1 for every (j,c)**, all n=2..5, w=2..5 (nw<=20; (5,5) skipped).
n=2: D_out=w, drop 1 | n=3: 2w, 2 | n=4: 3w, 3 | n=5: 4w, 4.  Target 4n-6 = 2,6,10,14.  So the function level gives n-1 of 4n-6 (matches the degree bound (n-1)w of phi2.md).

Proof that drop_out <= D-drop of any family S containing the outputs O.  Let U = span(1,inputs,S) >= W = span(1,inputs,O), pi = restriction to Z(j,c).
pi(U) = span(1,free inputs, pi(S)), so D(S)-D(S|Z) = [dim U -1 -V] - [dim pi(U) -1 -(V-n)] = dim ker(pi|U) - n (same for W).
ker(pi|W) = ker(pi|U) ∩ W <= ker(pi|U), hence drop_W <= drop_U.  Rigorous (W is exactly what "D of the outputs" computes; span(S) >= W because S contains O).
Products of outputs are not in span(S) unless S contains them, so they cannot be used; and the bound uses only the linear span.

## Task 2: annealing min over families of max_{j,c} D-drop (and Phi-drop)
Moves keep every output function exact (change a gate function, re-express each direct reader exactly; add/remove spare gates).  100 s per run, 4n-6 = 6 (n=3), 10 (n=4).
| (n,w) | start | cap | D-max-drop min | Phi-max-drop min |
|---|---|---|---|---|
| (3,3) | N50, mach, nat | 75 / none | 6 | 9 (=5n-6) |
| (3,4) | mach, N72 | 108 / none | 6 (N72 start stays 7) | 9 |
| (4,3) | mach, nat | 135 / none | 10 | 14 |
| (4,4) | nat_xor (130 gates), uncapped, 15k iters | none | 10 | not run |
Baselines before annealing: the same values (natural/machine best layer 4n-6 resp. 5n-6); no run went below.  So no counterexample to K=0 at the best layer;
the per-layer minimum (not the max) is as low as 3 (N50) and 4 (N72), but a good layer always exists.  Weak evidence only (short, local moves; (4,4) barely explored; Phi uses (5n-6)).

## Task 3: what remains
Natural net: per layer 2 AND-type classes per comparator, C=2n-3 comparators (n<=4) -> 4n-6 independent ANDs killed by Z(j,c).  The outputs supply only n-1 (one per adjacent rank pair;
consistent with, not separately verified).  The remaining 4n-6-(n-1) = 3n-5 (1, 4, 7 for n=2,3,4) must be interior non-output AND-type classes, about 3 per adjacent pair minus 2.
Proof of K_layer needs: (i) a rank (not count) lower bound: the dying members (those reading the fixed layer, plus second-order members reading dying carries) contain 3n-5-K
independent AND-type classes mod span(inputs, outputs, other classes) -- XOR-type classes contribute 0; (ii) choice of (j,c) by averaging over layers, since single layers fail
(per-layer minimum 3 at n=3), absorbing MSB/LSB savings (one AND merged into an output at the MSB layer, LSB carry initialisation) and cross-comparator sharing into K (observed K<=0 at best layer);
(iii) for n>=5 the comparator count 2n-3 is not valid, so the 4n-6 slope is itself conjectural.
