# B2 key-fixing: gate elimination when one whole key is fixed to 0^w / 1^w

Scripts: `b2kf_lib.py` (simplifier, `kill`), `b2kf_run.py` (stored + natural circuits), `b2kf_anneal.py` (adversary), `b2kf_dissect.py`.
Simplifier: fix key k to c^w, evaluate every gate as a truth table over the (n-1)w residual inputs, merge gates with equal-or-complementary
function (also constants / input literals), free negations, +1 only for a node/input needed in both polarities at the outputs; residual outputs =
ranks 1..n-1 (c=0) or 0..n-2 (c=1); kill = |S| - |simplified cone|. This functional merge is at least as strong as structural propagation, so kill is an upper estimate of structural kill.

| (n,w) | circuit (size) | min over (k,c) kill | max over (k,c) kill | 4w+1 | 4w-1 |
|---|---|---|---|---|---|
| (3,2) | machine sort (27) / ripple net (33) | 18 / 22 | 18 / 22 | 9 | 7 |
| (4,2) | machine sort (45) / ripple net (55) | 18 / 22 | 18 / 22 | 9 | 7 |
| (3,3) | N50 annealed (50) | 32 | 33 | 13 | 11 |
| (3,3) | machine sort (51) / net with 7w-4 cmp (51) / ripple net (54) | 34 / 34 / 36 | same | 13 | 11 |
| (4,3) | machine sort (85) / net-cmp17 (85) / ripple (90) | 34 / 34 / 36 | same | 13 | 11 |
| (3,4) | N72 annealed (72) = machine (72) / ripple (75) | 48 / 50 | same | 17 | 15 |

Adversary (SA over exact sorters, random gate rewires, objective = max kill then sum, size cap = start+slack 0..5, 100 s per run, 2-3 seeds per cell,
millions of steps): never improved the max kill: (3,2) 18, (4,2) 18, (3,3) 33, (4,3) 34, (3,4) 48 (sum of kills dropped by 1-2 only).
Per-key breakdown is flat: every key and both constants give the same kill within 1 (N50: 33/32 for keys 0,1, 33/33 for key 2).

Reading: kill = |S| - |residual| and the residual is always a sorter of n-1 keys of size 9 / 17 (w=2,3) / 24 (w=4) = the best (n-1)-key sorter, +-1.
All stored circuits have kill ~ 2x to 3x the 4w+1 threshold (33 vs 13, 48 vs 17), i.e. about 16w-15 at n=3 and the same at n=4 (the residual is a full (n-1)-sorter).
Which gates die: every gate reading a bit of key k (8..12 of them), the whole comparator chains and mux/swap gates of every comparator touching k,
and the k-dependent output gates. No XOR absorption effect: XOR-based mux/swap gates become wires/constants as usual; no circuit with max kill <= 4w-2
(or even <= 2(4w+1)) was found. So this route is NOT dead from the numerical side; but no lemma is derived: the data only says that to get kill < 4w+1 a sorter
would need residual >= |S|-4w, i.e. |S| ~ s(n-1,w)+4w, far below the best known |S| (n=3: 50 vs 17+13). Since known s(3,3)=50 > s(2,3)+4w+1=30, a kill >= 4w+1
statement is implied for optimal-ish circuits only if s(n,w) - s(n-1,w) >= 4w+1, which holds here by a wide margin (33 vs 13); for a general proof the lemma shape would be
"gates touching key k's bits plus the comparator logic between k and the others die", requiring a count of those gates, not tested beyond the above.
Caveat: annealing is local (rewire moves from known optima), not a proof; no different-structure sorters (e.g. bucket circuits for n>=5, w>=2) were tested since only n<=4 fits the exhaustive check.
