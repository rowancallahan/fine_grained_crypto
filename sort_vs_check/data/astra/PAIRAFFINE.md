# The first nonlinear gate

Work in a normalized, trimmed hypothetical seven-class derivation of
$F=\operatorname{maj}(a,b,\operatorname{maj}(c,d,e))$. Each input fixing
loses at most two classes. Gates before the first nonlinear gate $G$
are affine in the raw inputs. Here nonlinear means AND-type, including
input and output signs. The two parents of $G$ are affine forms.
Every counted gate has two distinct parent classes and a two-essential
truth table.

## A raw parent

Suppose one parent of $G$ is a raw variable $x$. Fix $x$ to its
controlling value for $G$. The class of $G$ becomes trivial, and
every child of $G$ and every other direct reader of $x$ becomes
trivial or a signed copy of an earlier parent after restriction.
The topological deletion argument in PAIRFIRST.md counts their
union. Consequently $x$ has no earlier reader, $G$ has exactly one
child, and any later direct reader of $x$ must be that child. This
last possibility matters. If the child has truth table $H$, its
parents are $x,G$, so together the two gates compute a Boolean
function only of $x$ and the other parent $L$ of $G$. They can be
replaced by one binary gate on $x,L$ and their descendants replayed.
The child cannot be an ancestor of $L$, and $G$ has no other uses.
That would give a six-class family, contradicting the unconditional
seven-class two-pair lower bound. Hence $G$ is the sole direct
reader of $x$.

Its other affine input $L$ is independent of $x$, since there is no
earlier reader. A derivative $D_x F=F|_{x=0}+F|_{x=1}$ can be one
only on the enabling half-space of $L$. The table of $G$ supplies
a controlling value of $L$ on which $G$ is constant as a function
of $x$, and every occurrence of $x$ in the output passes through
$G$.

For $x=a$ this derivative is $b+\operatorname{maj}(c,d,e)$.
Its support is the graph $b=1+\operatorname{maj}(c,d,e)$, which is
contained in no proper affine hyperplane of the four remaining
coordinates. An affine equation for the graph either has zero
coefficient on $b$, and then vanishes on all choices of $(c,d,e)$,
or expresses the majority as affine. The latter fails, for example
by the mixed quadratic term $cd$. The case $x=b$ is symmetric.
Thus $G$ cannot read either outer coordinate raw.

For $x=c$ the derivative is $(a+b)(d+e)$. Its support is the
affine plane cut by $a+b=1$ and $d+e=1$. The nonconstant affine
tests constant there have linear parts precisely $a+b$, $d+e$,
and $a+b+d+e$. Indeed their coefficients must agree on each of
the two free simultaneous flips $(a,b)$ and $(d,e)$. The
enabling half-space fixes the sign of each allowed test.
The other inner coordinates have the analogous three possibilities.
In particular any raw inner parent forces the other parent to
be a previously formed affine class, with at least one XOR gate
for a two-term test and at least three for the four-term test.
The last count follows by tracing the binary fan-in cone for a
parity of four essential raw variables.

## If there are exactly two nonlinear gates

The degree-three part of $F$ in Boolean ANF is
$(a+b)(cd+ce+de)$. Identify squarefree highest-degree parts of
products of linear forms with exterior products over $\mathbb F_2$.
Put $U=a+b$, $V=c+e$, and $W=d+e$. The cubic part is then
$U\wedge V\wedge W$.

Write the linear parts of the first nonlinear gate's parents as
$L_1,L_2$. Its quadratic part is $L_1\wedge L_2$. If only one
further nonlinear gate exists, its parents are each an affine
function plus either zero or one copy of the first nonlinear gate.
Their product has cubic part $L_1\wedge L_2\wedge L_3$ for a linear
form $L_3$: the product of two copies of the first Boolean gate
reduces to that gate by idempotence, and the cross terms multiply
one copy by an affine form. Subsequent XOR gates can only pass
this cubic part through or cancel it. Because the output cubic
part is nonzero, the two decompositions of that part agree.
For a nonzero decomposable exterior cube, the vectors whose
exterior product with it is zero are exactly the span of its
three factors. This follows by extending those independent
factors to a basis. Therefore both $L_1,L_2$ belong to
$\operatorname{span}(U,V,W)$.

Every vector in this span has even support in the outer block
and even support in the inner block. No raw variable belongs to
it. Thus in the two-nonlinear-gate case both parents of the first
nonlinear gate are earlier XOR classes. At least two such classes
must occur before that gate, since the factors of a nonzero
quadratic part are independent. The possible nonzero parent
supports are the three inner pairs, the outer pair, and the
three unions of the outer pair with an inner pair.

## Closing the two-nonlinear-gate case

Use independent linear coordinates $U,V,W,a,e$. In those coordinates
the exact Boolean ANF is
$$F=a+U(a+e)+UVW.$$
Indeed $ab=a(a+U)=a+aU$ and the inner majority is $e+VW$.
Write $P=\operatorname{span}(U,V,W)$ and compare linear forms modulo
$P$. The nonzero mixed label needed below is $D=[a+e]$. Every raw
wire has label $[a]$ or $[e]$, never $D$.

Up to output sign, write the first nonlinear gate as $K=L_1L_2$,
where $L_1,L_2$ are affine forms with linear parts in $P$. Work
through the remaining affine gates up to the second nonlinear gate.
Each wire has the unique form $A+\alpha K$, with $A$ affine and
$\alpha$ a bit, because $K$ has a nonzero quadratic part. The
coefficient $\alpha$ and the label $[A]$ add under XOR. Complement
leaves both unchanged. The two distinct first-parent classes have
coefficient zero and label zero, and each requires an earlier XOR.

The second nonlinear gate must have a parent involving $K$.
Absorb signs in its parents, and write the product either as
$(K+A)B$ or as $(K+A)(K+B)$. In the latter case Boolean idempotence
gives $(K+A)(1+A+B)$. Thus in both cases it is $(K+A)Q$ with $Q$
affine. The cubic part forces the linear part of $Q$ into $P$,
independent of the linear parts of $L_1,L_2$. This follows from
the exterior-product argument above. In the new independent
coordinates, $KQ$ depends only on $U,V,W$. All gates after the
second nonlinear gate are affine combinations of raw inputs,
$K$, and that second result. Hence the mixed quadratic part of
$F$ comes solely from $AQ$. It is the product of the quotient
part of $A$ in coordinates $(a,e)$ and the linear part of $Q$ in
$(U,V,W)$. Since the actual mixed part is $U(a+e)$, comparing
the two nonzero rank-one tensors forces $[A]=D$ and the linear
part of $Q$ to be exactly $U$. In particular $U$ cannot be the
linear part of either first-parent wire.

There must be at least one XOR after the second nonlinear gate.
Indeed, on setting $U=V=W=0$ the gate $(K+A)Q$ is a constant or
has nonconstant linear part $a+e$, whereas $F=a$. It cannot
itself supply the output even up to complement. With seven
classes and two nonlinear gates, there are therefore at most
four XOR gates before the second nonlinear gate. Two have
already been identified as the first-parent gates, leaving at
most two other XORs.

Any wire of coefficient one and label $D$ needs at least two
of these other XORs. To see this, trace the first such wire.
If there were only one other XOR in its ancestry, every available
parent of that XOR besides $K$ would be a raw wire, a constant,
or one of the two affine first-parent classes. To get coefficient
one it must read $K$, and adding one of those other wires cannot
produce label $D$. This argument counts XOR classes in the
normalized derivation, including possible sharing before $K$.

* **Only one parent contains $K$.** The other parent must be a
  wire with linear part $U$. Its XOR class differs from those
  of the first parents, and it has coefficient and label zero.
  If only two other XORs exist, the one with linear part $U$
  would have to be the only additional ancestor available to
  help form the coefficient-one label-$D$ wire. It supplies
  neither a nonzero label nor a coefficient-one intermediate;
  with just the remaining XOR applied to $K$ and one available
  wire, label $D$ is impossible.
* **Both parents contain $K$.** Their affine parts both have
  label $D$ because $[Q]=0$. These are distinct classes, since
  a product of the same class gives an affine function of that
  class and introduces no cubic term. With only two other XORs
  available, both would have to be the two required
  coefficient-one label-$D$ gates. The earlier one has no other
  such spare gate in its ancestry, contradicting the preceding
  count.

Thus exactly two nonlinear gates are impossible in seven
classes. At least two nonlinear gates are necessary for the
cubic term. The unresolved case has at least three nonlinear
gates and at most four XORs.
