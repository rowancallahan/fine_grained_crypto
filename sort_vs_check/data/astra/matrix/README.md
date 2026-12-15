# B2 gate bounds

Each cell gives sorter lower bound / checker upper bound. P means proved separation,
C means separation conditional on Four8, and ? means unresolved by these bounds.
The numbers themselves are unconditional. They need not be optimal.

| keys / bits | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|
| 2 | 2/1 P | 8/5 P | 12/9 P | 16/13 P | 20/17 P | 24/21 P | 28/25 P | 32/29 P |
| 3 | 6/3 P | 13/9 P | 20/19 P | 27/27 C | 34/35 ? | 41/43 ? | 48/51 ? | 55/59 ? |
| 4 | 9/5 P | 17/15 P | 26/29 ? | 35/41 ? | 44/53 ? | 53/65 ? | 62/77 ? | 71/89 ? |
| 5 | 12/7 P | 22/19 P | 32/39 ? | 43/55 ? | 54/71 ? | 65/87 ? | 76/103 ? | 87/119 ? |
| 6 | 15/9 P | 27/25 P | 39/49 ? | 51/69 ? | 64/89 ? | 77/109 ? | 90/129 ? | 103/149 ? |
| 7 | 18/11 P | 32/29 P | 46/59 ? | 60/83 ? | 74/107 ? | 89/131 ? | 104/155 ? | 119/179 ? |
| 8 | 21/13 P | 37/35 P | 53/69 ? | 69/97 ? | 85/125 ? | 101/153 ? | 118/181 ? | 135/209 ? |

For n ≥ 3 the [Lean proof](Bounds.lean) propagates the three-key bound by adding
2w per key and takes the maximum with the general bound. This gives
2nw + max(n−3,w−1), improving 2nw+n−3 whenever w ≥ n−1.
Four8 would give 2nw+w for w ≥ 2. At (3,4) that is 28 versus 27.
At (4,3) it gives only 27 versus 29, three short of strict separation.

Two-key bounds use the two distinct one-bit outputs and sortFamBound_two_4w
(file TwoKeyBase8.lean) for larger widths. Checker bounds use exists_checker_B2
and CheckerTwo.exists_checker_B2_two. From sort_vs_check run
`lake env lean data/astra/matrix/Bounds.lean` and
`python3 data/astra/matrix/grid.py | diff - data/astra/matrix/README.md`.
