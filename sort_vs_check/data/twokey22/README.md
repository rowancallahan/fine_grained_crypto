Scratch mirrors for the exact-7 analysis of two 2-bit keys (data only, not Lean proofs).
- m.cpp: pruned gate-list search (mirror of Sort22b `search`): k=5 -> 431k leaf nodes; k=6 -> 28M.
- rig.cpp: all 4-class 3-variable families containing the restricted min1/max1 (per variable a0/b0, constant 0/1): 9 classes each, 10.8k nodes each.
- ns.cpp (no class restriction), ns2.cpp (restricted classes in the 9-class union, both constants), ns3.cpp (constant 0 only): structured search where every
  non-AND/OR gate except one non-symmetric gate g restricts to a distinct non-trivial class under t:=0 and t:=1.
  Leaf nodes: 42186 (no union), 84 total (both constants + union), 4284 (constant 0 + union). No solution in any case.
- NOTE: `using namespace std` makes norm(int expr) call std::norm; cast to uint16_t.

## Nine classes at width 2 (seed 14 task, 2026-12-20; uncertified mirrors)
- `bfs_nine.cpp <p>` (p = 0 or 2 = variable a0 / b0 fixed): breadth-first search over class *sets* (deduplicated)
  for families with at most 8 classes containing the four sorter outputs. Pruning, each a consequence of the proved
  steps: restricting `t := c` leaves a family with 4 or 5 classes containing restricted min1/max1 (all such families,
  337 of size 5 and 9 of size 4 for each (p, c), enumerated inside the program, as in `rig5.cpp`); at most 2 dead
  gates per restriction; the family must still be completable within the remaining budget.
  Result: states per level 48 / 1277 / 4130 / 3183 / 0, no complete family: `N >= 9` holds (both p). About 1 s.
- `k8_dfs.cpp <p> 8 5 <canon> <sym>`: the same as an ordered gate-list DFS (`0 8 5 0 0` is the unreduced form):
  0 solutions, left-2 nodes 292478 (no canonical order), 18725 (canonical order, symmetric prefix).
  The unreduced Lean-style search would be about 35x the size of the one kernel-checked for `sort22_N8`.
- `seed14_check.py`: independent evaluator on `data/experiments/circs_2_2_9.json` (165 circuits) and
  `data/machine/circuits/sort_2_3.json`: all sort, 9 resp. 17 classes; top-tie kill (a0 = b0 := c) is 6 at width 2
  (all 165) and 7 at width 3.
