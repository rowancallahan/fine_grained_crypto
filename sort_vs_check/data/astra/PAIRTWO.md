# One repeated input and two internal fanout-two gates

Let $x$ be the only repeated raw input in a hypothetical seven-class
derivation. There are two internal fanout-two gates. Let $H$ be the
earlier one and $J$ the later one in the normalized topological order.
The ancestor cone of $H$ is a formula. Neither shared gate is the
output, since the derivation is trimmed.

## The first shared gate is one XOR

Suppose two single-read inputs $p,q$ are in the cone of $H$.
Every pair of distinct raw variables belongs to a witness triple
from PAIRONE.md, so choose a toggler $t$ and fix the other
variables to obtain ordinary majority on $p,q,t$. The output
uses $p,q$ exclusively through $H$. At each value of $t$ the map
from $H$ to the output is nonconstant, since the output cofactor
in $p,q$ is AND or OR. The two input offsets at the nonlinear
lowest common ancestor of $p,q$ in the formula for $H$ must
toggle, by comparing the linear coefficients as in PAIRONE.md.
The two disjoint input subtrees therefore each contain a
raw occurrence of $t$.

This already contradicts the fanout bound unless $t=x$ and
both original reads of $x$ are in those subtrees. But then
there is no further occurrence of $t$ elsewhere inside $H$
or outside that cone. At the fixed values of the other
variables, the unary context from the LCA to $H$ is the same
at both settings of $t$. The map from $H$ to the output is
also the same: both uses receive the same bit $H$, and any
downstream dependence on $t$ is exclusively through $H$.
Hence the output offset cannot toggle. The AND/OR cofactors
require that it toggle, since the effective input offsets at
the product are both zero for one cofactor and both one for
the other, while the constant coefficient of each target
cofactor is zero. This excludes two single-read inputs in the
cone even if there is a second branch after $H$.

The normalized formula for $H$ must therefore use only $x$
and at most one single-read input $s$. It needs two essential
variables to have a nontrivial class. The first gate in this
cone is necessarily $x+s$ up to sign, since every reader of
the repeated raw input is XOR-type. A second gate in the cone
could only combine the first gate with the remaining read of
$x$. Its truth table, composed with that of the first gate,
is one binary truth table on $x,s$. The first gate has no
other use, so this would reduce the total size to at most six
classes, a contradiction. Thus $H=x+s$ up to sign, and exactly
one read of $x$ is outside its cone.

## Witnesses outside the second cone

For a single-read probe outside both cones, unfolding both shared
gates leaves it a single leaf. If two such probes lie in a
witness triple, all three contexts at their LCA must receive the
toggler. A single-read toggler other than $s$ can appear at most
twice after unfolding: it is outside $H$, and only $J$ can
duplicate it. Thus it cannot supply the three contexts.

If the toggler is $s$, every occurrence of it is in a copy
of $H$. To supply three contexts there must be at least
three copies of $H$ after unfolding. If neither outgoing
edge of $H$ leads to $J$, there are only two copies. If both
lead to $J$, the two copies of $J$ together occupy at most two
contexts, since the probes are outside both cones. Therefore
**exactly one** outgoing edge of $H$ leads to $J$, and the
two copies of $J$ and the other use of $H$ must occupy
different contexts at the LCA. This conclusion uses cone
membership of whole subtrees, rather than the raw count of
unfolded occurrences.

A consequence is that the three single-read inputs other
than $s$ cannot form a witness triple with at least two of
them outside the cone of $J$. In such a triple choose the two
outside inputs as probes. Its third input is single-read and
different from $s$, and the preceding bound excludes it.

The main remaining cases have one or both probes inside
$J$ and hence potentially duplicated after unfolding. The
proof for $H$ does not immediately transfer: a probe in
$J$ can occur through a read of $H$ which also has a
second use outside $J$. The escaping read of $x$ can
likewise enter $J$ or a later context. A general exclusion
of the two-branch pattern remains open.
