# Five exact losses at any interior pair

Hand proof for review. Only the finite Boolean facts in AstraSlice.lean and the
general loss accounting in AstraLoss.lean have been machine-checked here.

**Claim.** In any two-key sorter of width at least three, for each fixed
non-end pair some tie value loses at least five classes. This implies
PairFiveAt3 without the size premise. Together with TwoKeyBase9 it would
give the width-three seed by seed14_of_base9. The 224-gate example makes
five sharp for the unrestricted statement.

Take a normalized Der in gate order. Ignore signs throughout. Gates are
nontrivial and distinct up to complement. Each gate depends essentially
on both operands as a binary operator, since a unary result would be
trivial or repeat an earlier class. Call a gate a reader if it directly
uses either distinguished input a,b. Call the two output gates for this
level P,Q. These are distinct nontrivial classes. On each tie every reader
is lost (constant or unary on the other parent), as are P and Q (constant).
Count each index once, as in der_exact_loss. The one-tie count equals the
zero-tie count for the dual by complementing the free rows.

Fix all other inputs. The slices of P include a, b, AND, and those of Q
include a, b, OR. To obtain the projections, order the higher bits strictly
either way. To obtain AND/OR, tie the higher bits. Consequently each output
and each output XOR either distinguished bit needs at least two readers in
its inclusive prefix. Indeed a single reader taking both bits supplies just
one fixed binary function through which all slices would factor. The projections
rule this out for the outputs, and parity together with a directed difference
rules it out for the XORs (AstraSlice.two_slices). A single reader taking
one bit misses the other completely. Each of these six functions is
noncanalizing in both distinguished bits: after fixing either bit it still
takes both values, using a projection slice for outputs and a parity slice
for XORs. Each varies with the other inputs for some fixed a,b.

Suppose both tie losses are at most four.

## No output can be a reader

If an output reads a distinguished literal x, its other operand must be
the class X = output XOR x. Indeed neither row of the binary operator
can be constant and the literal is essential (reader_parity). X is
nontrivial and vanishes on both ties. It is distinct from P,Q, which vary
between the ties. If X is itself a reader of y, the same argument gives
its other operand as output XOR x XOR y. This is either the output itself
(impossible by order) or the opposite output, since P XOR Q = a XOR b.

First consider the earlier output. If it reads x, X cannot be a reader by
the preceding paragraph. At least two readers precede or compute X, hence
strictly precede X. These two, X and both outputs give five losses.
Thus the earlier output is not a reader, and has at least two readers
strictly before it. These two and the outputs now exhaust both budgets.
If the later output reads x, its X must be one of those two readers since
X is lost on both ties. But then X requires the earlier output as a parent,
contradicting their order.

## Exactly two readers

The two readers precede the first output. Every other gate except the
outputs survives on both ties. In particular, on either tie those surviving
gates and the free literals have mutually distinct nonconstant classes.
Any successor of a gate constant on even one tie must be among the four
lost indices, since that successor becomes unary or constant.

**A reader takes both bits.** Call it C, and the other D. If both readers
take both bits, both are constant on each tie. No internal nonreader can
use them. The first output therefore either depends only on the pair,
misses it, or takes one such reader and a nonconstant-on-both-ties operand.
In the last case a constant output at both ties with opposite values
requires two constant rows of its binary operator, contradicting essentiality.

Otherwise D reads just one bit x. The bit other than x is read only by C.
Flipping it always changes the sorted result (the sum of the integer keys
changes). Thus C distinguishes this flip at either value of x, so C is
parity up to sign. In particular C takes the *same* constant on both ties.
If D directly takes C as its other input, both readers are pair-only and
the preceding argument applies. Otherwise the other input of D is independent
of the pair: no internal nonreader can consume C, and D cannot precede
itself. D is nonconstant on at least one tie, since its other operand is
nonconstant and the operator depends essentially on it. The first output
must take C directly, as without it there is no route from the other bit.
Its second operand is nonconstant on at least one tie (D, a surviving gate
or a free literal). The row selected by C must then be constant on that
tie and gives the same constant on the other tie. Contradiction.

**Both readers take one bit each.** They must read different bits.
Each is XOR up to sign: its other operand is independent of the unique
bit read there, and for every attained value of that operand, the operator
must distinguish a flip of the bit. Both operand values occur, so apply
reader_parity with operands exchanged. Following the other operand through
any consecutive reader chain therefore expresses each input of the first
output as a base wire XOR a parity of a,b and a sign. The base is a free
literal or a surviving gate, since a constant would make the first reader
in the chain trivial. This does not assume that surviving gates are
independent of the pair.

Both inputs of the first output are therefore nonconstant on both ties.
Its binary operator has to produce opposite constant values on the two
ties, so every row and column attains both values (two_constant_results).
It is XOR up to sign. The two bases must coincide up to complement on the
zero tie, hence are the same class globally by survival and distinctness.
They cancel globally, making the first output a function of the pair alone.
This contradicts the projection slices and completes the hand argument.

## Formal progress and scope correction, 2026-12-21

The argument uses only the existence of a higher bit. It includes the
bottom pair at any width ≥ 2. In AstraPrefix.lean, namespace AstraSlice,
sample_sort proves the three slices. Theorem prefix_two proves the two
distinct readers in the inclusive prefix for either output, optionally
XORed with either bit and optionally complemented. Its reads predicate
is definitionally equal to PairReader. The proof factors all three slices
through one fixed binary table under the assumption of at most one reader.
Theorems no_unary and der_essential prove the normalized-gate essentiality
step. All four use only standard axioms. The budget argument, remaining
reader cases and dual transfer are still hand reasoning here.
