# Cell (4,3), B2 (all two-input gates)

**Summary.** The proved sorter bound goes up from 25 to **26** (`SortVsCheck/Cell43.lean`, `sortFamBound_four_three`): the (3,3) bound 20 plus one key, 2·3 = 6. The checker is still 29, and resynthesis found no smaller checker at (4,3) or (4,4). Separation needs 30, so the shortfall is **4**. None of the proved techniques reaches 30. Three single open statements would each be enough; they are stated in Lean as conditionals.

## (1) Checkers
| cell | formula (n−1)(4w−3)+(n−2) | best found |
|---|---|---|
| (4,3) | 29 | 29 (window resynthesis, 2 seeds × 1500 s, plus the earlier run) |
| (4,4) | 41 | 41 (window resynthesis, 2 seeds × 1500 s) |

Below the formula, sharing is known only at w = 2 (CheckerTwo, 5n−5−n%2). It does not lift to higher w: the w=2 trick shares work inside the AND of all the low-part comparisons. Lexicographic composition needs each pair's low comparison on its own.

## (2) What each proved technique gives at (4,3)
| route | chain | bound |
|---|---|---|
| general (`sortFamBound_general`) | 2nw+n−3 | 25 |
| (3,3) proof + key removal (`sortFamBound_three_three`, `sortFamBound_succ`) | 20 + 6 | **26** |
| column w=2 + layer (`widthStep_layer`, step 2n = 8) | B(4,2) = 17 (general; 8+4+4 = 16 via keys) → 17 + 8 | 25 |
| (3,2) + theta step (`widthStep_three_seven`) + key | 12 + 7 + 6 | 25 |
| two keys (`sortFamBound_two_4w`) + 2 keys | 12 + 12 | 24 |

Shortfall from the best route: 30 − 26 = 4.

## Open statements, each enough for `StrictSeparation 4 3` (Lean conditionals in Cell43.lean)
| statement | proved now | needed | upper limit known |
|---|---|---|---|
| key step 3→4 keys at w=3 (`of_keyStep`) | 6 | 10 | B2 per-key kill on the found (4,3) sorters is ≥ 30 (perkey_scope.md) |
| SortFamBound 3 3 (`of_33`) | 20 | 24 | SORT(3,3) ≤ 51 |
| SortFamBound 4 2 (`of_42`) | 17 | 22 | SORT(4,2) ≤ 45 |

Routes that cannot work:
- **Two-key route.** It is capped by SORT(2,3) ≤ 17, which gives at most 17 + 12 = 29 < 30 while the key step stays 2w.
- **A theta-type top-layer step for n = 4.** If it gives what it gives at n = 3 (2n+1 = 9), the result is 17 + 9 = 26, no gain; the step would need to be 13.
