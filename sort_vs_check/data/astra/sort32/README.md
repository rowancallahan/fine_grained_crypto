# First-gate cubes for SORT(3,2) at 14 or 15 gates

For six inputs ordered by key and then most-significant bit first, `python3 -B data/astra/sort32/first_gate.py` prints twelve representatives covering all 75 first gates. Each row gives the two parent indices, the truth table in order 00, 01, 10, 11, and the orbit size. The four parent types are within-key mixed, cross-key high/high, cross-key mixed and cross-key low/low. Each has three operation orbits represented by AND, a signed AND and XOR.

Permuting whole keys leaves the sorted outputs invariant. Complementing every input bit complements the sorted output keys and reverses their ranks. Both transformations preserve the output requirements up to complement. Normalize transformed gate functions to zero on the all-zero input, absorbing gate signs in later truth tables. For the first gate, complementing both arguments also requires XORing the table by its old 11 entry. Reversing the order of parent indices transposes the truth table.

To use these cubes in a copy of `resid_sat.py`, pass width 2 and an empty FIX string. The current parser already skips empty fields. Put `first_gate.py` beside the copy. Replace the entire `for K in cube:` line with the following code and run one instance for each `cube=0` through `cube=11` at each size.

```python
import first_gate
assert W == 2 and not fix and G in (14, 15)
assert len(cube) == 1 and 0 <= cube[0] < 12
representative, _ = list(first_gate.orbits())[cube[0]]
cl.extend(first_gate.clauses(V, representative))
```

Start the adjacent-pair ordering loop at `g = 1` instead of `g = 0`. Pinning the first gate can prevent swapping it with a subsequent independent gate, so its outgoing ordering boundary is exempt. For the remaining boundaries choose the lexicographically least sequence of parent pairs among topological orders beginning with the pinned gate. If an adjacent independent pair after that gate is decreasing, swapping it improves the sequence at the first changed position. The input indices of the swapped code at that position are unchanged because both gates read only earlier wires. This proves the remaining clauses preserve coverage.

The orbit and unit-clause checks use finite enumeration. No solver was run. The partition applies at each fixed gate count and does not infer monotonicity of the exact-size encoding with its gate-use constraints.
