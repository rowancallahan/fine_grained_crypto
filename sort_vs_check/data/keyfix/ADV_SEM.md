# ADV_SEM: min over SL families containing a sorter of max over the 2n extreme fixings of kill'_dce  (target to beat: 4w-2)

Scripts: `advsem.py` (fast kill'_dce, independent reimplementation of semantic.py via masked tables; optional exact M by branch and bound),
`run_small.py` (exhaustive over SAT-enumerated circuits in ../keystep/enum), `ls_sem.py` (simulated annealing: gate insert / delete-with-rewire / op change / rewire,
sorter classes must stay present; cost = max kill'_dce, then sum, then N). Best circuits: `adv_sem_{3_2,3_3,4_2}_best.json` (verify_sl: SL valid, sorter exact).

## Degenerate n = 2
The residual 1-key "sorter" is the identity, targets are trivial, M = 0, so kill' = N(S) >= opt(2,w): (2,2) = 9 (all 14 stored opt circuits, all 48 of size 10,
all 478 of size 11: min over circuits of max kill'_dce = 9; the exact M is also 0), vs 4w-2 = 6. (2,3): >= 17 (best known N) vs 10. No refutation possible at n=2.

## Exhaustive (3,1)  (4w-2 = 2, 4w = 4)
size 6 (12 circuits), size 7 (1019 class-sets), size 8 (33023 circuits, enumeration capped): min over circuits of max kill'_dce = 4 in all three
(and exact M gives the same 4 for sizes 6, 7). Non-minimal families do not help (max over circuits rises to 5-6). 4 = 4w > 4w-2.

## Local search (heuristic, 100 s each, single core), min max kill'_dce found; "N" = classes of the best family
| cell | start | min max kill'_dce | N | 4w-2 | ratio |
|---|---|---|---|---|---|
| (3,2) | plain_3_2 (N=33, kill' 22) | 20 | 30 | 6 | 3.3 |
| (3,2) | layermenu ls_3_2_s0 (N=30, 19-20) | 18 | 28 | 6 | 3.0 |
| (3,2) | keystep adv_compose_3_2 (N=27, kill' 18) | 18 | 27 | 6 | 3.0 |
| (3,2) | plain_3_2 with N <= 40 cap, other seed | 20 | 30 | 6 | 3.3 |
| (3,3) | layermenu best_3_3 (N=57) | 36 | 53 | 10 | 3.6 |
| (4,2) | plain_4_2 (N=55) | 20 | 50 | 6 | 3.3 |
| masked (designated-key capped) families, e.g. two_3_2_42 | - | 388 / 47 on non-designated / designated | 437 | 6 | other keys >= 250 |
Every minimum found is symmetric (all 2n fixings equal), and equals N - M with M = 9-11 at (3,2) (about opt of the residual (2,2) sorter, 9-11), M = 17 at (3,3), 30 at (4,2).
The search drives it only by shrinking N toward the best sorter; it never found a gate set whose residual sorter cone stays large (M close to N).

## Scaling in w (n = 3): exact 4 (w=1), heuristic 18 (w=2), 36 (w=3): roughly 4w, 18, 36, i.e. growing about like w^2 or faster, vs 4w-2 = 2, 6, 10.
(n=4: 4 at w=1 (comparator networks: N=10 minus 6), 20 at w=2.)

## Verdict
No family with max kill'_dce < 4w-2 was found at any cell; exact where n=2 or w=1 (kill' = 4 > 2 at (3,1), kill' = N >= 9 at (2,2)). At w >= 2, n >= 3 the best is
~3x 4w-2 (heuristic only: SA, not exhaustive). No adversary (shared masks, entangled cones) in these runs got M near N: masked families that cap one key at 2w by
the ordinary count keep 40-100+ under kill'_dce on the capped key (SEMANTIC.md) and 250+ on the others. Caveat: kill'_dce is an upper bound on exact kill'-complement
(M_dce >= M_exact), i.e. kill'_dce <= true kill'; exact M was computed only for n=2 and (3,1).
