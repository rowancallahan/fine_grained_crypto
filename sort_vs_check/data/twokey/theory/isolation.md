# Isolation fixing (top layer) and the COMPARE/MOVE/SHARED split of kills  (scripts: iso_lib.py, iso_run.py, iso_roles.py)

Setup. Top bits: key k := 0 and all other keys := 1 (min isolated; side 0), or key k := 1, others := 0 (max isolated; side 1). Optionally key k's low bits := const (low in {none,0,1}).
Image classes / kill' as in semantic_kill.md (`semk_lib.Img` generalised to arbitrary `fixed`; outputs = all output wires, trivial ones drop out, so the residual outputs are exactly sort(n-1,w-1) of the others' low bits).
kill' = N - cone (cone = reverse-delete upper bound on M, 3 restarts, so kill' is a LOWER bound on the true semantic kill'). Syn = syntactic kill (N - #nontrivial image classes), max over k, side, low.
Max over all k, side, low (n*w<=12) or k in {0,n-1} (larger nets). Duals (complements) swap side 0/1, so they are covered by the max over sides. Target = 4w+4n-10.

## Task 1 table  (family, n, w, N, syn kill, kill' best, M=N-kill', target)
| family | n,w | N | syn | kill' | M | target | N(n,w)-N(n-1,w-1) natural |
|---|---|---|---|---|---|---|---|
| ripple net | 2,w=2..5 | 12/19/26/33 | =N | =N | 0 | 6/10/14/18 | (residual sort(1,.) trivial: everything dies) |
| ripple net | 3,2 / 3,3 / 3,4 / 3,5 | 36/57/78/99 | 32/45/59/73 | 33/45/59/73 | 3/12/19/26 | 10/14/18/22 | 34/45/59/73 |
| ripple net | 4,2 / 4,3 / 4,4 | 60/95/130 | 48/59/73 | 51/59/73 | 9/36/57 | 14/18/22 | 54/59/73 |
| doubling plain / layermenu best,bestZ | 3,2 / 3,3 / 4,2 / 4,3 | 33/54-57/55/95 | 29/43-45/43/59 | 30/43-45/46/59 | 3/11-12/9/36 | 10/14/14/18 | same as nets |
| machine sorter (N=best) | 3,2 / 3,3 | 27 / 54 | 24 / 42 | 24 / 42 | 3 / 12 | 10 / 14 | |
| k8 hls (LS-min kill) | 3,2 / 3,3 | 30 / 55-89 | 26 / 43-77 | 26 / 43-77 | 4 / 12 | 10 / 14 | |
| keystep adv_compose / sa_*_a,b | 3,2 / 4,2 | 27 / 45-46 | 24 / 36-37 | = syn | 3 / 9 | 10 / 14 | (sa_2_3_* are not sorters, ok=False; ignore) |
| ls_*_s*(layermenu) | 3,2 / 3,3 / 4,2 / 4,3 | 30-38 / 55-81 / 55-61 / 93 | 26-34 / 43-69 / 43-47 / 57 | 26-34 / 43-69 / 46-50 / 57 | 4 / 12 / 9-11 / 36 | 10/14/14/18 | |
| keyfix gen_* (chain masks) | 2,3 / 3,2 | 276-291 / 863-1078 | 271-286 / 858-1073 | 276-291 / 861-1076 | 0 / 2 | 10 / 10 | residual collapses to sort(2,1) |
| keyfix/twokey adv_* | 3,2 / 3,3 / 4,2 | 318-337 / 695 / 759 | 313-332 / 627 / 714 | 316-335 / 664 / 748 | 2-3 / 31 / 11 | 10/14/14 | |
| layermenu adv_chain/adv_top | 3,2 | 369 / 564 | 364 / 559 | 367 / 562 | 2 | 10 | |
| bz sorter_3_3_1 | 3,3 | 638 | 404 | 597 (low=0, k=2, side 1) | 41 | 14 | 45 (no-low: kill' 490, M=148) |
| bz sorter_3_3_2 | 3,3 | 639 | 418 | 608 (low=1) | 31 | 14 | (no-low 367) |
| bz sorter_4_3_1 | 4,3 | 1142 | 536 | 827 (low=1) | 315 | 18 | 59 (no-low 473, M=669) |
| k8 hunt_top cap12 / cap16(thin_new s14) | 3,3 | 1225 | 865 | 1142 | 83 | 14 | |
| k8 hunt_top cap4_s2 | 3,3 | 1263 | 619 | 921 (low=0) | 342 | 14 | |
(others in thin_new/cap30 etc. not run: ~90 s each.)

Findings Task 1.
* Isolation kills every family by far more than the target 4w+4n-10 (e.g. 59 vs 18 at 4,3; 45 vs 14 at 3,3). Natural ripple nets: kill' = N(n,w) - N(n-1,w-1) EXACTLY for w>=3 (3,3: 45; 3,4: 59; 3,5: 73; 4,3: 59; 4,4: 73); at w=2 kill' is 1..3 and 3 (n=4: 3+... ) short of that (M = N(n-1,1)+3 resp. 3), i.e. the residual is the n-1 key 1-bit sorter plus 3 classes (the pass-through of key k and the 2 compare classes of its low bit).
  w=2: kill' falls 1 (n=3: 33 vs 34) resp. 3 (n=4: 51 vs 54) short of that, M = N(n-1,1)+3 resp. N(3,1)+3: three classes of the isolated key's low bit pass-through survive in the residual.
  Closed form for ripple nets (C(n) = #comparators = 1,3,5,9 for n=2..5): kill' = C(n)(7w-2) - C(n-1)(7(w-1)-2), about 7 per comparator layer, versus target 4w+4n-10, which is 3-5x smaller. For n=2 the residual is empty and kill' = N.
* Every family in data/ (n<=4, w<=3; w=2 for many) has kill' >= 24 (n=3) / 36 (n=4), i.e. >= 2x the target; minimal known (N=best) sorters kill 24/42 (3,2 / 3,3), best 4,3 = 59.
* Masked families (bz, cap, chain masks) have huge kill' because the mask chain depends on the isolated key's top bit; M = N - kill' is 31-342 but NOT small for bz without fixing the low bits of key k (no-low: kill'=367..490, 473 for n=4): fixing low bits of k (low=0/1) is worth +100..350 classes for bz/cap/hunt, none for natural families. Unmasked (chain-mask) gen_* families have M = 0..2 (the residual is trivially sort(2,1) resp. empty).
* Natural nets: best at k=0, side 0 (key 0 meets the most comparators); masked families prefer k=1,2 with low-bit fixing.

## Task 2: role classification (natural ripple net; roles from the generator, comparator = d_j=a_j^b_j (SHARED, w), gt chain (COMPARE, 1+3(w-1)), p_j = gt&d_j (MOVE), min/max outputs a_j^p_j, b_j^p_j (MOVE, 2w); total 7w-2). PARTS.md counts d inside COMPARE (4/bit), here separated.
Dead classes by role per comparator column (dead = trivial image, merged duplicate, or not in cone); layers = bit index j of the gate.
* Z(0,c) (all tops := c; syntactic kill = kill' for w>=3): n=3: 21 = 3 comparators x 7; n=4: 35 = 5 x 7; per comparator exactly SHARED 1 (d_0), COMPARE 3 (chain step j=0), MOVE 3 (p_0 + 2 outputs at j=0): 7 = 4 + 3 holds for w=3,4 and n=2,3,4. For w=2 (last layer = layer 1) the kill is 8 (syn: +d_1) resp. 9 (semantic: SHARED 2, COMPARE 3, MOVE 4) per comparator: 24/27 (n=3), 40/45 (n=4).
* Isolation at k=0 (n=3,w=4): per layer j kills by comparator: layer 0: 21 (3x7), layers 1,2: 14 (2 comparators x 7, comparator 1 on the other two keys survives as sort(2,w-1)), last layer 10 (2x5). Dead roles 9 SHARED /23 COMPARE /27 MOVE = survivors 3/7/9 exactly = the comparator on w-1 bits (3w'... w'=3: d=3, chain 7, move 9 -> 19 = 7(w-1)-2). So: killed comparators die completely (7w-2 each), the surviving comparator drops its layer j=0 slice (7 classes: 1+3+3), and the "per layer 7 = 4 + 3" decomposition holds at EVERY layer j<w-1 of the killed comparators; the last layer costs 5 (d_{w-1}, initial gt, p, two outputs), i.e. 7(w-1)+5 = 7w-2.
* n=4,w=3 isolation (k=0): comparators 0 and 2 (those touching key 0) die fully (19 each), comparators 1,3,4 lose layer 0 only (7 each): 38+21 = 59 = N(4,3)-N(3,2); layers {0:35, 1:14, 2:10}.
* Masked families (bz, cap, chain masks) have huge kill' because the mask chain depends on the isolated key's top bit; M = N - kill' is 31-342 but NOT small for bz without fixing the low bits of key k (no-low: kill'=367..490, 473 for n=4): fixing low bits of k (low=0/1) is worth +100..350 classes for bz/cap/hunt, none for natural families. Unmasked (chain-mask) gen_* families have M = 0..2 (the residual is trivially sort(2,1) resp. empty).
* Natural nets: best at k=0, side 0 (key 0 meets the most comparators); masked families prefer k=1,2 with low-bit fixing.

## Task 2: role classification (natural ripple net; roles from the generator, comparator = d_j=a_j^b_j (SHARED, w), gt chain (COMPARE, 1+3(w-1)), p_j = gt&d_j (MOVE), min/max outputs a_j^p_j, b_j^p_j (MOVE, 2w); total 7w-2). PARTS.md counts d inside COMPARE (4/bit), here separated.
Dead classes by role per comparator column (dead = trivial image, merged duplicate, or not in cone); layers = bit index j of the gate.
* Z(0,c) (all tops := c; syntactic kill = kill' for w>=3): n=3: 21 = 3 comparators x 7; n=4: 35 = 5 x 7; per comparator exactly SHARED 1 (d_0), COMPARE 3 (chain step j=0), MOVE 3 (p_0 + 2 outputs at j=0): 7 = 4 + 3 holds for w=3,4 and n=2,3,4. For w=2 (last layer = layer 1) the kill is 8 (syn: +d_1) resp. 9 (semantic: SHARED 2, COMPARE 3, MOVE 4) per comparator: 24/27 (n=3), 40/45 (n=4).
* Isolation at k=0 (n=3,w=4): per layer j kills by comparator: layer 0: 21 (3x7), layers 1,2: 14 (2 comparators x 7, comparator 1 on the other two keys survives as sort(2,w-1)), last layer 10 (2x5). Dead roles 9 SHARED /23 COMPARE /27 MOVE = survivors 3/7/9 exactly = the comparator on w-1 bits (3w'... w'=3: d=3, chain 7, move 9 -> 19 = 7(w-1)-2). So: killed comparators die completely (7w-2 each), the surviving comparator drops its layer j=0 slice (7 classes: 1+3+3), and the "per layer 7 = 4 + 3" decomposition holds at EVERY layer j<w-1 of the killed comparators; the last layer costs 5 (d_{w-1}, initial gt, p, two outputs), i.e. 7(w-1)+5 = 7w-2.
* n=4 isolation: comparators 0,2 (touch key 0 twice) die fully (19 each at w=3), comparators 1,3,4 lose layer 0 only (7 each): total 38+21 = 59 = 35 + (something): exactly N(4,3)-N(3,2).
* Masked families: no role classification (role = which gate of a generated chain/mask is not defined; blockzero's d_i are XORs with mask and merge into classes of the mask chain). Not done.
Conclusion: compare+move decomposition (3+3, plus 1 shared) per comparator layer is exact for natural ripple/plain/best families; layer kill ~7 per comparator, so a top-layer peel kills 7 per comparator (21 for n=3, 35 for n=4) and isolation kills 7 per comparator-layer for comparators not on the surviving sub-network, 7(w-1)+5 for those that die fully.
