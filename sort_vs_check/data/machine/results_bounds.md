# Machine-constructed upper bounds (constructed, not minimal)

Cells outside the prior table use L = nk-1 (check), 3n-4 (sort, k = 1; Threshold52.lean), max(2nk+n-3, nk+2n-3) (sort, k >= 2).
U = best verified circuit (machine programs + simplifier + SAT window resynthesis, or prior data,
whichever is smaller). L = proved lower bound (sort: max(2nk+n-3, nk+2n-3); check: nk-1),
or prior/solver value if larger. Circuits: `circuits/KIND_n_k.json`; verification exhaustive
for nk <= 16, else random + structured tests (3000 random, 3000 sorted/reversed/duplicate inputs).

## CHECK

| n | k | L | U | status | U source | construction |
|---|---|---|---|---|---|---|
| 2 | 1 | 1 | 1 | exact | machine | ripple comparators + AND chain |
| 3 | 1 | 3 | 3 | exact | machine | ripple comparators + AND chain |
| 4 | 1 | 5 | 5 | exact | machine | ripple comparators + AND chain |
| 5 | 1 | 7 | 7 | exact | machine | ripple comparators + AND chain |
| 6 | 1 | 5 | 9 | open | machine | ripple comparators + AND chain |
| 7 | 1 | 6 | 11 | open | machine | ripple comparators + AND chain |
| 8 | 1 | 7 | 13 | open | machine | ripple comparators + AND chain |
| 9 | 1 | 8 | 15 | open | machine | ripple comparators + AND chain |
| 10 | 1 | 9 | 17 | open | machine | ripple comparators + AND chain |
| 11 | 1 | 10 | 19 | open | machine | ripple comparators + AND chain |
| 12 | 1 | 11 | 21 | open | machine | ripple comparators + AND chain |
| 13 | 1 | 12 | 23 | open | machine | ripple comparators + AND chain |
| 14 | 1 | 13 | 25 | open | machine | ripple comparators + AND chain |
| 15 | 1 | 14 | 27 | open | machine | ripple comparators + AND chain |
| 16 | 1 | 15 | 29 | open | machine | ripple comparators + AND chain |
| 2 | 2 | 5 | 5 | exact | machine | ripple comparators + AND chain |
| 3 | 2 | 8 | 9 | open | machine | CheckerTwo 9-gate double-comparison blocks |
| 4 | 2 | 7 | 15 | open | machine | CheckerTwo 9-gate double-comparison blocks |
| 5 | 2 | 9 | 19 | open | machine | CheckerTwo 9-gate double-comparison blocks |
| 6 | 2 | 11 | 25 | open | machine | CheckerTwo 9-gate double-comparison blocks |
| 7 | 2 | 13 | 29 | open | machine | CheckerTwo 9-gate double-comparison blocks |
| 8 | 2 | 15 | 35 | open | machine | CheckerTwo 9-gate double-comparison blocks |
| 2 | 3 | 9 | 9 | exact | machine | ripple comparators + AND chain |
| 3 | 3 | 8 | 19 | open | machine | ripple comparators + AND chain |
| 4 | 3 | 11 | 29 | open | machine | ripple comparators + AND chain |
| 5 | 3 | 14 | 39 | open | machine | ripple comparators + AND chain |
| 6 | 3 | 17 | 49 | open | machine | ripple comparators + AND chain |
| 7 | 3 | 20 | 59 | open | machine | ripple comparators + AND chain |
| 8 | 3 | 23 | 69 | open | machine | ripple comparators + AND chain |
| 2 | 4 | 7 | 13 | open | machine | ripple comparators + AND chain |
| 3 | 4 | 11 | 27 | open | machine | ripple comparators + AND chain |
| 4 | 4 | 15 | 41 | open | machine | ripple comparators + AND chain |
| 5 | 4 | 19 | 55 | open | machine | ripple comparators + AND chain |
| 6 | 4 | 23 | 69 | open | machine | ripple comparators + AND chain |
| 7 | 4 | 27 | 83 | open | machine | ripple comparators + AND chain |
| 8 | 4 | 31 | 97 | open | machine | ripple comparators + AND chain |
| 2 | 8 | 15 | 29 | open | machine | ripple comparators + AND chain |
| 3 | 8 | 23 | 59 | open | machine | ripple comparators + AND chain |
| 4 | 8 | 31 | 89 | open | machine | ripple comparators + AND chain |
| 5 | 8 | 39 | 119 | open | machine | ripple comparators + AND chain |
| 6 | 8 | 47 | 149 | open | machine | ripple comparators + AND chain |
| 7 | 8 | 55 | 179 | open | machine | ripple comparators + AND chain |
| 8 | 8 | 63 | 209 | open | machine | ripple comparators + AND chain |
| 9 | 8 | 71 | 239 | open | machine | ripple comparators + AND chain |
| 10 | 8 | 79 | 269 | open | machine | ripple comparators + AND chain |
| 11 | 8 | 87 | 299 | open | machine | ripple comparators + AND chain |
| 12 | 8 | 95 | 329 | open | machine | ripple comparators + AND chain |
| 13 | 8 | 103 | 359 | open | machine | ripple comparators + AND chain |
| 14 | 8 | 111 | 389 | open | machine | ripple comparators + AND chain |
| 15 | 8 | 119 | 419 | open | machine | ripple comparators + AND chain |
| 16 | 8 | 127 | 449 | open | machine | ripple comparators + AND chain |
| 17 | 8 | 135 | 479 | open | machine | ripple comparators + AND chain |
| 18 | 8 | 143 | 509 | open | machine | ripple comparators + AND chain |
| 19 | 8 | 151 | 539 | open | machine | ripple comparators + AND chain |
| 20 | 8 | 159 | 569 | open | machine | ripple comparators + AND chain |
| 2 | 16 | 31 | 61 | open | machine | ripple comparators + AND chain |
| 3 | 16 | 47 | 123 | open | machine | ripple comparators + AND chain |
| 4 | 16 | 63 | 185 | open | machine | ripple comparators + AND chain |
| 5 | 16 | 79 | 247 | open | machine | ripple comparators + AND chain |
| 6 | 16 | 95 | 309 | open | machine | ripple comparators + AND chain |
| 7 | 16 | 111 | 371 | open | machine | ripple comparators + AND chain |
| 8 | 16 | 127 | 433 | open | machine | ripple comparators + AND chain |
| 2 | 32 | 63 | 125 | open | machine | ripple comparators + AND chain |
| 3 | 32 | 95 | 251 | open | machine | ripple comparators + AND chain |
| 4 | 32 | 127 | 377 | open | machine | ripple comparators + AND chain |
| 5 | 32 | 159 | 503 | open | machine | ripple comparators + AND chain |
| 6 | 32 | 191 | 629 | open | machine | ripple comparators + AND chain |
| 7 | 32 | 223 | 755 | open | machine | ripple comparators + AND chain |
| 8 | 32 | 255 | 881 | open | machine | ripple comparators + AND chain |

## SORT

| n | k | L | U | status | U source | construction |
|---|---|---|---|---|---|---|
| 2 | 1 | 2 | 2 | exact | machine | batcher network (1 comparators), AND/OR |
| 3 | 1 | 6 | 6 | exact | machine | batcher network (3 comparators), AND/OR |
| 4 | 1 | 10 | 10 | exact | machine | batcher network (5 comparators), AND/OR |
| 5 | 1 | 12 | 16 | open | machine | full-adder recursion (parity chain + thermometer of carries) |
| 6 | 1 | 15 | 22 | open | machine | best of networks / FA recursion / pair-merge recursion per level |
| 7 | 1 | 18 | 27 | open | machine | full-adder recursion (parity chain + thermometer of carries) |
| 8 | 1 | 21 | 34 | open | machine | full-adder recursion (parity chain + thermometer of carries) |
| 9 | 1 | 23 | 38 | open | machine | full-adder recursion (parity chain + thermometer of carries) |
| 10 | 1 | 26 | 47 | open | machine | full-adder recursion (parity chain + thermometer of carries) |
| 11 | 1 | 29 | 51 | open | machine | full-adder recursion (parity chain + thermometer of carries) |
| 12 | 1 | 32 | 60 | open | machine | full-adder recursion (parity chain + thermometer of carries) |
| 13 | 1 | 35 | 64 | open | machine | full-adder recursion (parity chain + thermometer of carries) |
| 14 | 1 | 38 | 72 | open | machine | full-adder recursion (parity chain + thermometer of carries) |
| 15 | 1 | 41 | 76 | open | machine | full-adder recursion (parity chain + thermometer of carries) |
| 16 | 1 | 44 | 86 | open | machine | full-adder recursion (parity chain + thermometer of carries) |
| 2 | 2 | 9 | 9 | exact | machine | batcher network (1 comparators), SAT-optimal SORT(2,2) box |
| 3 | 2 | 13 | 27 | open | machine | batcher network (3 comparators), SAT-optimal SORT(2,2) box |
| 4 | 2 | 17 | 45 | open | machine | batcher network (5 comparators), SAT-optimal SORT(2,2) box |
| 5 | 2 | 22 | 68 | open | machine | bucket: per-value indicators [key >= v], one 1-bit sort each, XOR decode (tricks.py) |
| 6 | 2 | 27 | 90 | open | machine | bucket: per-value indicators [key >= v], one 1-bit sort each, XOR decode (tricks.py) |
| 7 | 2 | 32 | 109 | open | machine | bucket: per-value indicators [key >= v], one 1-bit sort each, XOR decode (tricks.py) |
| 8 | 2 | 37 | 134 | open | machine | bucket: per-value indicators [key >= v], one 1-bit sort each, XOR decode (tricks.py) |
| 2 | 3 | 12 | 18 | open | machine | batcher network (1 comparators), shared-xor 7w-3 |
| 3 | 3 | 20 | 54 | open | machine | batcher network (3 comparators), shared-xor 7w-3 |
| 4 | 3 | 25 | 90 | open | machine | batcher network (5 comparators), shared-xor 7w-3 |
| 5 | 3 | 32 | 162 | open | machine | batcher network (9 comparators), shared-xor 7w-3 |
| 6 | 3 | 39 | 216 | open | machine | batcher network (12 comparators), shared-xor 7w-3 |
| 7 | 3 | 46 | 288 | open | machine | batcher network (16 comparators), shared-xor 7w-3 |
| 8 | 3 | 53 | 342 | open | machine | batcher network (19 comparators), shared-xor 7w-3 |
| 2 | 4 | 16 | 25 | open | machine | batcher network (1 comparators), shared-xor 7w-3 |
| 3 | 4 | 27 | 75 | open | machine | batcher network (3 comparators), shared-xor 7w-3 |
| 4 | 4 | 33 | 125 | open | machine | batcher network (5 comparators), shared-xor 7w-3 |
| 5 | 4 | 42 | 225 | open | machine | batcher network (9 comparators), shared-xor 7w-3 |
| 6 | 4 | 51 | 300 | open | machine | batcher network (12 comparators), shared-xor 7w-3 |
| 7 | 4 | 60 | 400 | open | machine | batcher network (16 comparators), shared-xor 7w-3 |
| 8 | 4 | 69 | 475 | open | machine | batcher network (19 comparators), shared-xor 7w-3 |
| 2 | 8 | 32 | 53 | open | machine | batcher network (1 comparators), shared-xor 7w-3 |
| 3 | 8 | 55 | 159 | open | machine | batcher network (3 comparators), shared-xor 7w-3 |
| 4 | 8 | 65 | 265 | open | machine | batcher network (5 comparators), shared-xor 7w-3 |
| 5 | 8 | 82 | 477 | open | machine | batcher network (9 comparators), shared-xor 7w-3 |
| 6 | 8 | 99 | 636 | open | machine | batcher network (12 comparators), shared-xor 7w-3 |
| 7 | 8 | 116 | 848 | open | machine | batcher network (16 comparators), shared-xor 7w-3 |
| 8 | 8 | 133 | 1007 | open | machine | batcher network (19 comparators), shared-xor 7w-3 |
| 9 | 8 | 150 | 1484 | open | machine | batcher network (28 comparators), shared-xor 7w-3 |
| 10 | 8 | 167 | 1696 | open | machine | batcher network (32 comparators), shared-xor 7w-3 |
| 11 | 8 | 184 | 2014 | open | machine | batcher network (38 comparators), shared-xor 7w-3 |
| 12 | 8 | 201 | 2226 | open | machine | batcher network (42 comparators), shared-xor 7w-3 |
| 13 | 8 | 218 | 2544 | open | machine | batcher network (48 comparators), shared-xor 7w-3 |
| 14 | 8 | 235 | 2809 | open | machine | batcher network (53 comparators), shared-xor 7w-3 |
| 15 | 8 | 252 | 3127 | open | machine | batcher network (59 comparators), shared-xor 7w-3 |
| 16 | 8 | 269 | 3339 | open | machine | batcher network (63 comparators), shared-xor 7w-3 |
| 17 | 8 | 286 | 4505 | open | machine | batcher network (85 comparators), shared-xor 7w-3 |
| 18 | 8 | 303 | 4770 | open | machine | batcher network (90 comparators), shared-xor 7w-3 |
| 19 | 8 | 320 | 5194 | open | machine | batcher network (98 comparators), shared-xor 7w-3 |
| 20 | 8 | 337 | 5459 | open | machine | batcher network (103 comparators), shared-xor 7w-3 |
| 2 | 16 | 63 | 109 | open | machine | batcher network (1 comparators), shared-xor 7w-3 |
| 3 | 16 | 96 | 327 | open | machine | batcher network (3 comparators), shared-xor 7w-3 |
| 4 | 16 | 129 | 545 | open | machine | batcher network (5 comparators), shared-xor 7w-3 |
| 5 | 16 | 162 | 981 | open | machine | batcher network (9 comparators), shared-xor 7w-3 |
| 6 | 16 | 195 | 1308 | open | machine | batcher network (12 comparators), shared-xor 7w-3 |
| 7 | 16 | 228 | 1744 | open | machine | batcher network (16 comparators), shared-xor 7w-3 |
| 8 | 16 | 261 | 2071 | open | machine | batcher network (19 comparators), shared-xor 7w-3 |
| 2 | 32 | 127 | 221 | open | machine | batcher network (1 comparators), shared-xor 7w-3 |
| 3 | 32 | 192 | 663 | open | machine | batcher network (3 comparators), shared-xor 7w-3 |
| 4 | 32 | 257 | 1105 | open | machine | batcher network (5 comparators), shared-xor 7w-3 |
| 5 | 32 | 322 | 1989 | open | machine | batcher network (9 comparators), shared-xor 7w-3 |
| 6 | 32 | 387 | 2652 | open | machine | batcher network (12 comparators), shared-xor 7w-3 |
| 7 | 32 | 452 | 3536 | open | machine | batcher network (16 comparators), shared-xor 7w-3 |
| 8 | 32 | 517 | 4199 | open | machine | batcher network (19 comparators), shared-xor 7w-3 |

## Exact-synthesis runs

| kind | n | k | size | result | time (s) |
|---|---|---|---|---|---|
| sort | 5 | 1 | 12 | TIMEOUT | 120.1 |
| sort | 5 | 1 | 13 | TIMEOUT | 120.1 |
| sort | 5 | 1 | 14 | TIMEOUT | 120.1 |
| sort | 5 | 1 | 15 | TIMEOUT | 120.1 |
