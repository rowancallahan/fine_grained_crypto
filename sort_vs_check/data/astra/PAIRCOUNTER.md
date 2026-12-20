# Counterexample to `PairKillOpen`

All sums below are XOR. Let
$F=\operatorname{maj}(x_1,x_2,\operatorname{maj}(x_3,x_4,x_5))$.
With the first polarity true and the second false, a `prl` returns the tail on a differing raw
pair and the common raw value on an equal raw pair, so this is a `Ch 4 F 8 0`.
A `Ch 4 _ 4 0` has exactly three essential coordinates. Its only
pair level is over a nonconstant trivial function, hence a literal
independent of both pair variables.

Any restriction eligible for the conclusion of `PairKillOpen` must
fix two of the $x_i$. Fixing only auxiliary variables does not change
$F$. Fixing one outer variable makes the output the AND or OR of the
other outer variable with the inner majority. Fixing one inner variable
makes the inner majority the AND or OR of the remaining inner variables.
In each case all four remaining essential variables are still essential.
Indeed majority can be made to copy either outer argument by making the
other outer argument and its tail opposite, and can be made to copy its
tail by making the two outer arguments opposite. AND and OR each depend
on both their independent arguments. Thus no fixing involving an
auxiliary coordinate qualifies. In what follows we show exactly two
losses for **every** two-essential fixation whose residual qualifies.

## Family

For each $i$ take disjoint fresh pads $z_i,r_i$ and compute
$X_i=x_i+z_i$ and $Y_i=X_i+r_i$. Use $Y_i,r_i,z_i$ as the three
shares of $x_i$. If $R=x_3x_4+x_3x_5+x_4x_5$, then
$F=x_1x_2+x_1R+x_2R$. Expanding the shares gives distinct degree-two
and degree-three products $M_1,\ldots,M_L$, each using just one share
from each of its distinct blocks. Here $L=9+6\cdot27>1$. Compute these
by binary ANDs, sharing identical partial products and using each
multiblock product class only once. The same convention applies
if a degree-two final summand is also used as an intermediate.

Take fresh distinct pads $p_j$ and compute $B_j=M_j+p_j$.
Compute prefix sums of the $B_j$ up to their full sum, using $B_1$
itself for the first prefix. Then remove $p_1,\ldots,p_L$ successively
by XOR, starting at the full sum. After removing the first $i$ pads
the wire computes $F+\sum_{j>i}p_j$, with output $F$ at $i=L$.
This finite sequence of genuine binary operations is a straight-line
derivation, so the set of its computed functions is SL with $F$ a wire.

## Class accounting

Work with multilinear Boolean polynomials over $\mathbb F_2$.
Classes modulo complement are distinguished by their nonconstant
monomials. With no fixing, or after any two essential fixings, the
three shares in every block have distinct nonzero homogeneous linear
parts, namely those of $Y_i,r_i,z_i$. In a fixed block the first
part is $z_i+r_i$. For a multiblock product, the highest degree
part is the product of those linear parts, unaffected by constant
offsets. Its support consists of all choices of one variable from
each chosen linear form. The blocks are disjoint, so there is no
cancellation and this support determines the block set and the
support of each chosen form. Consequently all distinct multiblock
products stay distinct modulo complement and nontrivial. Moreover
their highest degree part contains a monomial involving an auxiliary
$r_i$ or $z_i$, because every chosen share has an auxiliary variable
in its linear part.

Among the encoding gates, the two fixed $X_i$ become literals.
All other $X_i$ and all $Y_i$ survive with distinct degree-one
parts: within a block the surviving $X_i$ has the part $x_i+z_i$
and $Y_i$ always also has $r_i$. They cannot merge with the multiblock
products of degree at least two. The pad-free output, before or after
an eligible fixing, is nontrivial and independent of every auxiliary
variable. It cannot merge with any surviving encoding or product,
each of which depends on an auxiliary variable.

All other gates have nonempty $p$-support, meaning the set of $p_j$
with coefficient one. The $B_j$ have singleton supports. Noninitial
prefix sums have initial interval supports of size at least two.
The pad removals other than the last have proper nonempty terminal
interval supports. These are all distinct except for the last
singleton $\{p_L\}$, shared by $B_L$ and $F+p_L$. That pair is
distinct modulo complement: their XOR has nonconstant part
$F+M_L$, where $M_L$ retains a highest-degree term containing
an auxiliary variable and $F$ has no such term. The same proof
holds with $F$ and $M_L$ restricted. Every gate with at least two
$p$ variables is nontrivial. A singleton is also nontrivial, as its
pad-free part is the corresponding multiblock product or the
nontrivial majority output. These classes cannot merge with any
pad-free class.

Thus for every eligible fixing the family loses exactly the two
classes of $X_i$ whose essential coordinates were fixed, rather
than the required four. Eligible fixings do exist, for example
$x_1=0,x_2=1$ retains the inner majority. This refutes the universal
family statement, without giving a smaller comparator circuit or
deciding whether an appropriate minimal-family induction holds.

## Reproduction and scope

Run `python3 pair_counter.py` in this directory. This independent symbolic
check uses 186 inputs (5 essential, 10 share pads, 171 summand pads).
With products built left to right in increasing block order, it reports
729 classes initially and 727 for all 32 restrictions leaving exactly
three essential variables. This set includes all eligible restrictions.
The script computes exact multilinear coefficients, stripping the constant
term only for class counting. The argument above is a paper proof.
The counterexample has not been formalized in Lean.
