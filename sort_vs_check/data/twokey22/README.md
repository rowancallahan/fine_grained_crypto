Scratch mirrors for the exact-7 analysis of two 2-bit keys (data only, not Lean proofs).
- m.cpp: pruned gate-list search (mirror of Sort22b `search`): k=5 -> 431k leaf nodes; k=6 -> 28M.
- rig.cpp: all 4-class 3-variable families containing the restricted min1/max1 (per variable a0/b0, constant 0/1): 9 classes each, 10.8k nodes each.
- ns.cpp (no class restriction), ns2.cpp (restricted classes in the 9-class union, both constants), ns3.cpp (constant 0 only): structured search where every
  non-AND/OR gate except one non-symmetric gate g restricts to a distinct non-trivial class under t:=0 and t:=1.
  Leaf nodes: 42186 (no union), 84 total (both constants + union), 4284 (constant 0 + union). No solution in any case.
- NOTE: `using namespace std` makes norm(int expr) call std::norm; cast to uint16_t.
