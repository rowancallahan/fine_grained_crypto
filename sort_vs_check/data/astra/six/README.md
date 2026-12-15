# Width two — excluding 13 classes via a four-input restriction

The three low-rank outputs of a width-two sorter with two leading bits set
to zero need eight B2 classes. The SAT check excludes seven gates, and a
truth-table-checked eight-gate witness attains the bound. This supplies a
computational exclusion of a 13-class width-two sorter via the existing
class-loss lemmas. The exclusion has not been formalized in Lean.

## Reduction

Suppose a width-two sorter has 13 classes. The existing width-one bound
requires six classes.

- If a leading-bit fixing loses at least four, `claimB8_kill` peels to
  at most five classes.
- If every leading-bit fixing loses at most two, `peel_eight_of_L8 l8Theta`
  gives the same contradiction.
- Otherwise orient a three-loss fixing to zero by duality. Within the
  remaining ten-class family, `two_data` and `last_two5_first` supply
  the first nonsymmetric gate and a second leading bit to fix. The
  two rank classes AND and OR and that gate give at least three losses
  in `three_le_card_KSet` and `lemma_K`. This leaves at most seven
  classes, with two leading bits fixed to zero.

Write the remaining leading bit as `y` and the three low bits as
`a,b,c`, with `y` in the key of `c`. The three low-rank outputs on
`y=0` are AND, majority and OR of `a,b,c`. On `y=1` they are
`a AND b`, `a OR b`, and `c`. Permuting input keys lets the same
SAT instance cover any pair of fixed leading bits.

Restrict the family using `sl_cmp` and normalize by complement. In
the straight-line order, retain each nontrivial class at its first
occurrence. Trivial parents are constants or signed atoms, and parents
in earlier classes can be expressed using their normalized
representatives. A gate for a new class cannot have a constant parent
or two parents of the same class, as it would reduce to a unary
function of the other parent. Absorb signs into the B2 operations.
The result uses at most one gate per class, and the three target
outputs already have normalized sign. The SAT encoding permits
padding a shorter program with constant gates.

## Reproduce

From `sort_vs_check`, with Python 3 and `python-sat==1.9.dev27` available:

```sh
python3 -B data/astra/six/residual.py
```

The script first enumerates the six optimal one-bit families using
three-bit truth-table closure. A seven-gate residual with one projection
in each family is ruled out separately, and the unrestricted check
then excludes all seven-gate residuals without using this classification.
The solver variables describe two distinct predecessors, a binary truth
table, and a gate-evaluation column on all 16 input assignments. Two SAT
engines check the unrestricted seven-gate instance, and the eight-gate
model is also checked directly by enumerating valid truth-table operations
on the decoded predecessor columns.
Glucose's proof trace is replayed with MiniSat's propagation interface.
The run verified 147,469 reverse-unit-propagation additions and the final
conflict. Clause deletions can be ignored because every retained clause
was justified from the original formula.

## Truth table for the certificate

Row index is `a + 2*b + 4*c + 8*y`. The keys are `a, b, c+2*y`.
Read the low bit of each sorted key from smallest to largest.
Bit 0 of each hexadecimal column is row 0. In order the columns are `0x8880`, `0xeee8`, `0xf0fe`.

| Row | a | b | c | y | Low of min | Low of middle | Low of max |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 1 | 1 | 0 | 0 | 0 | 0 | 0 | 1 |
| 2 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| 3 | 1 | 1 | 0 | 0 | 0 | 1 | 1 |
| 4 | 0 | 0 | 1 | 0 | 0 | 0 | 1 |
| 5 | 1 | 0 | 1 | 0 | 0 | 1 | 1 |
| 6 | 0 | 1 | 1 | 0 | 0 | 1 | 1 |
| 7 | 1 | 1 | 1 | 0 | 1 | 1 | 1 |
| 8 | 0 | 0 | 0 | 1 | 0 | 0 | 0 |
| 9 | 1 | 0 | 0 | 1 | 0 | 1 | 0 |
| 10 | 0 | 1 | 0 | 1 | 0 | 1 | 0 |
| 11 | 1 | 1 | 0 | 1 | 1 | 1 | 0 |
| 12 | 0 | 0 | 1 | 1 | 0 | 0 | 1 |
| 13 | 1 | 0 | 1 | 1 | 0 | 1 | 1 |
| 14 | 0 | 1 | 1 | 1 | 0 | 1 | 1 |
| 15 | 1 | 1 | 1 | 1 | 1 | 1 | 1 |

The SAT size counts binary gate slots. The UNSAT result applies to N because
each first occurrence of a nontrivial class modulo complement needs at most
one slot. Constants and signed literals use none. Complemented inputs and
output normalization are absorbed in the binary operation. Both parents of
a new class must come from distinct nonconstant classes or input variables,
since a Boolean function of a single bit is constant or a signed copy.
All target columns start with zero, so their normalized representatives are
the desired outputs. A shorter program can pad with constant gates.
