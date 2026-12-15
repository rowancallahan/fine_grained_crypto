# fam14: exhaustive search for SortFamBound 3 2 14 / SortFamBound 2 3 14 (pathfinding; search-checked, not a proof)

`fam.cpp` (`g++ -O2 -o fam fam.cpp`): `./fam n w B [splitdepth lo hi]`. Finds SL families (sets of
non-trivial classes mod complement, 64-bit truth tables normalised so bit0 = 0, each class = AND-type
(4 polarities) or XOR of two earlier wires; wires = literals of variables + earlier classes) of size <= B
containing all n*w sorter outputs. Variable i*w+j = key i bit j (j=0 MSB); output (k,j) = bit j of k-th smallest.
`FOUND size k: ...` prints a first family of each improved size; `RESULT` line gives nodes/time.

## Search
* DFS over SETS. Canonical order = greedy: at each step the added class is the smallest buildable one of the final set.
  Implemented lazily: when x is chosen among candidates, every earlier-tried sibling (all candidates < x) is
  forbidden for the rest of that branch (also if re-generated later). Each buildable set is thus visited exactly once
  (a set S is reached iff its greedy order is followed; greedy order exists since S is buildable).
* Budget prune: |S| + #missing outputs <= B; when equal only outputs are candidates.
* Symmetry (checked by code at start: the group maps the output set to itself up to complement): permutations of keys
  and complement of all inputs (min<->max). Used only at the root: first class x1 (smallest atom-op in the family)
  must equal its orbit-minimum, and root candidates with smaller orbit-min are forbidden. Complete: in an orbit of families,
  one with least x1 survives.
* No other pruning (a "non-target must be used" prune was considered but a future wire can serve many pairs, so not sound as a cheap count).
* Chunking: nodes at depth `splitdepth` numbered in DFS order, `./fam n w B d i i+1` runs chunk i; `runchunks.sh n w B d N`
  runs all N chunks (4 parallel) into logs/. Number of depth-2 chunks: 711 for (A), 1542 for (B) (independent of B for B>=9;
  get it from `./fam n w B 2 0 0` -> splitcount). Chunks are unbalanced; use depth 3 (A: 38630, B: 82888 chunks)
  for the heavy ones (e.g. A B=11 chunk 620 = 95 s; at B>=12 many depth-2 chunks exceed 2 min).

## Results
Validation 2 keys x 2 bits: no family <= 8 (4.6 s, logs/val_2x2_B8.log); 9-class family found
`a0a 33cc 5050 8c8c a0a0 f500 fafa fd8c ce40` (matches Sort22b).

| case | B | result | CPU time (chunked) | max chunk |
|---|---|---|---|---|
| A (3x2) | <=8,9 | none | 0.4 s | - |
| A | 10 | none | 39 s (711 chunks) | 1.4 s |
| A | 11 | none | 2728 s (711 chunks, 179M nodes) | 95 s |
| B (2x3) | 9 | none | 15 s (1542 chunks) | 0.4 s |
| B | 10 | none | 432 s (1542 chunks, 51M nodes) | 25 s |
| A, B | <=8 | none | <0.1 s | |

So: no SL family of size <= 11 for (A), none of size <= 10 for (B).  (Logs: logs/*_d2.log, one line per chunk.)

## Extrapolation (growth per extra budget unit ~ x60-80)
(A): B=12 ~ 2e5 CPU-s (~60 CPU-h), B=13 ~ 1.5e7-1e8 CPU-s (~ 0.5-3 CPU-years).
(B): B=11 ~ 2e4 CPU-s (~5 CPU-h), B=12 ~ 1e6, B=13 ~ 6e7 CPU-s (~2 CPU-years).
Budget 13 is infeasible with this search; it needs a much stronger prune (e.g. sound usage/lookahead bounds) or a smarter algorithm.
