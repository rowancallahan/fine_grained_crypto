# Amortised kill' (scripts: amort_lib.py, amort_run.py, amort_anneal.py)

Target: sum_j max_c kill'_j >= a*n*w - K*n - K'*w - K'' (a>4).  kill' = N - M_c, M_c = cone upper bound (reverse delete, 2 restarts), so kill' values below are LOWER bounds
(the cone was never the bottleneck: nothing came close to the threshold).  Layer j = bit j (0 = MSB) of all keys.  "tight" = kill == |R_j u C_j(c)| for some c; "weak" = max_c kill' <= 4(n-1).
`python3 amort_run.py n w` reproduces the table; `amort_anneal.py n w {S,T,W} seed secs start slackN` is the neutral-drift annealer (mutate one gate / output pointer, keep if still a sorter, N <= best+slackN).

## Table (all builders, n=2,3,4 x w=3,4,5; per family: overhead = N - best known sorter, #tight, #weak, S = sum_j best kill', a_eff = S/(n w))
| family | n | w | N (overhead) | #tight | #weak | per-layer best kill' | a_eff |
|---|---|---|---|---|---|---|---|
| net xor-ripple | 2/3/4 | 3-5 | 19/57/95 (+1/+3/+5 at w=3; grows 7(w-1)... see below) | 0 | 0 | 7 / 21 / 35 (=7*#comparators, w-independent) | 3.5 / 7 / 8.75 |
| net mux | 2/3/4 | 3-5 | 28/84/140 (w=3) | 0 | 0 | 11 / 33 / 55 | 5.3-5.4 / 10.7 / 13.4 |
| net prefix | 2/3/4 | 3-5 | 19/57/95 (w=3) | 0 | 0 | 8 / 24 / 40 | 4 / 8 / 10 |
| masked every layer (layer/chain/gray, xor,mux) | 2/3/4 | 3-5 | base + 2n(w-1) (gray: + n(w-1) more) | 0 | 0 | base + overhead EXACTLY (n=4,w=5 xor: N 165->181/189, kill' 35->51/59, M=130 always) | 5.5-19.5 |
| reader gadget (strat1 A on top min output) | 2 | 3-5 | +4 | 0 | 0 | 11 (7 + 4) | 5.5 |
| blockzero (Gray-chain-like masks) | 3 / 4 | 3 | 638 (+584) / 1142 (+1052) | 1 (j=0,c=0 only) | 0 | 100-129, 447-461, 441-444 / 192, 713, 812 | 110-115 / 143 |
| machine sorter | 3 | 3 | 54 (+0) | 0 | 0 | 18,21,18 | 6.3 |
| annealed (S/T/W) n=2,w=3 | 2 | 3 | 17 | 1 (last layer) | 0 | 7,7,6 | 3.3 |
| annealed n=2,w=4 | 2 | 4 | 24-25 | 1 (last layer) | 0 | 6,8,7,5 | 3.25 |
| annealed n=3,w=3 | 3 | 3 | 51 | 0 | 0 | 18,21,18 | 6.3 |
Natural-builder overhead vs best known (small_cases upper): n=2: 19/26/33 vs 18/25/-, n=3: 57/78/99 vs 54/75/-, n=4: 95/130/165 vs 90/125/-.  Earlier data (semantic_kill.md): 165 minimal n=2,w=2 circuits tight at the LAST layer (kill'=5..7).

## Findings
1. Max #tight layers on any family with small overhead is 1 (the last layer at n=2; none for n>=3; blockzero: only the top layer, c=0, at overhead 584/1052, and kill' there is 100/192).  Annealing for #tight (T mode, 6 seeds x w=3,4 and n=3) never reached 2.
2. #kill'-weak layers = 0 everywhere.  Min best-kill' per layer seen: n=2: 5 (last layer of the w=2 minimal circuits; 6 for w=3,4 annealed, 7 natural), n=3: 18, n=4: 35 -- versus 4(n-1) = 4, 8, 12.  Even the annealed circuits sit at 6n (n=3) per layer.
3. Masking is exactly neutral for M_c: M_c (= N - kill') is unchanged by every mask/gadget rewrite (n=4,w=5: M=130 xor, 185 mux, for plain / layer / chain / gray masks; n=2 gadget M=12=19-7).  So masks buy syntactic tightness and pay it back 1:1 in overhead AND 1:1 in kill'.  Net: (kill' - overhead) is invariant.  Weak-while-overhead-free cannot be built this way.
4. Natural families: per-layer best kill' = 7*(#comparators) (xor), independent of w: sum_j = c(n)*w, i.e. the K'*w slack term absorbs it and a_eff = 7C(n)/n which exceeds 4 for n>=3 (7, 8.75) but is 3.5 at n=2 (so a>4 at n=2 relies on K'w slack; at n>=3 on data only).
5. SIDE FINDING (verify!): annealing found sorters with fewer classes (Fam.N, the project's class count) than small_cases upper bounds: (n,w)=(2,3): 17 < 18; (2,4): 24 < 25; (3,3): 51 < 54 (all pass kf.sort_ok).  (2,3) example, 21 gates, outputs [17,21,25,18,22,26], wires 0-5 inputs: 
   gates=[((1,0,1,0),2,5),((0,1,1,0),1,4),((0,0,1,0),1,4),((0,0,1,0),6,7),((0,1,1,1),8,9),((0,1,1,0),0,3),((0,0,1,0),0,3),((0,0,1,0),10,11),((0,1,1,1),12,13),((0,1,1,0),0,3),((0,0,0,1),14,15),((0,1,1,0),0,16),((0,1,1,0),3,16),((0,1,1,0),1,4),((0,0,0,1),14,19),((0,1,1,0),1,20),((0,1,1,0),4,20),((0,1,1,0),2,5),((0,0,0,1),14,23),((0,1,1,0),2,24),((0,1,1,0),5,24)] (duplicate functions share one class).  Dead gates also count in N; if size counts gates literally, the improvement may be an artifact of class sharing.

## Per-strategy verdicts under kill' + amortisation + slack
Setup facts: kill' >= kill >= |R u X| per layer; one needs, for all but O(K) layers, max_c kill' >= a*n - K'.  Proved so far: 2n+1 per layer (TS-A), i.e. a_proved = 2; the gap to a>4 is the factor 2 = the old two-sided "2|RX| + f(n)" statement, still open at every layer.
* S1 (disjoint death sets): NOT revived.  Gadget A uses only readers, dies already in R; under kill' it is free AND costs +4 overhead with +4 kill' (M unchanged) -- survives as a counterexample to "private extra death".  Surviving statement: kill' - overhead >= |RX| + g only.
* S2 (Lemma O on every top output): partly revived.  Failure was "alive masks force no death": kill' removes it for masked families (bz: kill 6 -> kill' 100).  Remaining: unmasked minimal families have only reader deaths: E >= 2*#(mid XOR-reader thresholds) = 2n per side, so statement gained: per layer max_c kill' >= 2n+1, not > 4n.
* S3 (layers): REVIVED as a framework.  Its failure (Gray-chain masks tight at every step) is purely syntactic; kill' sees through them (gen_chain kill' >= 145, bz >= 100; M invariant).  An all-layers-tight family needs a K-inflation of F_end (T3) and none exists cheaply: <=1 tight layer found; a bounded number of tight layers is exactly what K*n slack pays for.  Statement now provable-in-principle: Sum_j max_c kill'_j >= sum_j (|RX_j|) - K*n + sum_{non-tight j} (slack_j), with proved |RX_j| >= 2n; still needs slack_j >= (a-2)n on non-tight layers (data: kill - |RC| = 1..2 only on tight-ish layers, but kill'/|RC| ~ 1.3 and kill' ~ 6-9n for n>=3).
* S4 (cofactor-image counting): partly revived.  "Top-layer sum constant in w" is now harmless (amortisation wants per-layer constants), but "pair-map re-counts reader deaths" and wrong-direction residual bound remain: gives <= |R| ~ 2n per layer, same a=2.
* S5 (reduction to two-key): NOT revived at the pair level.  One-sided pair step false for n>=3 and pair extras coincide (hitting set 1): constant f.  Its blockzero obstruction (pair steps 4, thin masked) disappears under kill' (masked) -- the survivor is "chain of single-top fixings" with kill' in place of kill: one tight layer is slack.
* TS-A: unchanged (kill_c >= |R u X u P_c|, hence kill' >= 2n+1 per side per layer, a=2).  With slack: closes n=2 only up to the AND/OR direct-reader case, where one bad layer is absorbed by K*n.
Net: kill' + amortisation removes the two obstructions that were about ONE tight layer (S3, S4-top) or ALIVE masks (S2, S5-bz); what survives everywhere is the unmasked reader-only core giving a=2, and no family (natural, masked, gadget, annealed, bz) shows fewer than ~6n best kill' per layer for n>=3, so a>4 is supported empirically but unproved.
