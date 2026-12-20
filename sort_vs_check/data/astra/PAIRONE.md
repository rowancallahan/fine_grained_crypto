# One repeated raw input: the single-branch case

With one repeated raw input, the internal fanout excess is two.
There are two possibilities: one gate $H$ of fanout three,
or two gates of fanout two. The following constraints concern
the first possibility. They also apply to any cone whose
internal nodes other than its root do not branch, provided
the indicated probe inputs reach the output exclusively
through that root.

A witness triple consists of either all three inner variables,
or both outer variables and one inner variable. Fixing the
two omitted raw inputs oppositely reduces the nested majority
to ordinary majority on that triple. We call two of its
variables the probes $p,q$ and the remaining one the toggler $t$.

## Two probes inside the cone

Suppose $p,q$ are single-read inputs in the ancestor cone of
$H$. That cone is a formula. On a witness restriction and at
each fixed value of $t$, the output depends on $p,q$ only
through the bit $H$. Its unary dependence on that bit must
be nonconstant, since the majority cofactor is nonconstant.
Hence the two cofactors of $H$ in $(p,q)$ must be respectively
AND and OR, up to potentially different output complements.

Inside the formula for $H$, the lowest common ancestor of
$p,q$ is nonlinear. Otherwise its output would be affine in
$(p,q)$, and so would any unary context over it for a fixed
$t$. At this nonlinear gate the two children are unary
affine maps of the probes with slope one. The context up to
$H$ and then to the output also has slope one. Expanding
the gate as a signed product, the coefficients of $p$ and
$q$ force **both** input offsets to change between the two
settings of $t$: those coefficients are both zero for AND
and both one for OR, and output complementation cannot
change either coefficient. Thus $t$ has a raw occurrence
in each of the two disjoint input subtrees of the LCA in
the cone of $H$. The output context can use $t$ elsewhere
and is not charged to this cone. In particular $t$ must be
the repeated raw input, with both original reads inside
the cone.

## Two probes outside the cone

If both probes are outside the cone and single-read, each
appears only once after unfolding $H$ into three copies.
The three-context argument in PAIRBRANCH.md now applies
to that formula. Each context requires an occurrence of
$t$. If $t$ is outside the cone, it has at most two raw
occurrences, so this is impossible. If $t$ is single-read,
all three copies of $H$ must lie in different contexts.
If $t$ repeats and both original reads are inside the cone,
the same three-copy placement is necessary; if only one
read is inside, the outside read may supply a context.

## Excluding the fanout-three branch

The proof that the first shared gate is one XOR in PAIRTWO.md
also applies here. Its ancestor cone is a formula. If two single-read
probes entered this cone, its two LCA input offsets would require
both occurrences of the repeated toggler, leaving no occurrence
to change the output offset. The context outside the cone sees
both probes solely through its root, irrespective of how many
uses that root has. Thus the cone has at most one single-read input,
and any two-gate cone on the repeated input and that single-read
input compresses to one gate. Write $H=x+s$ up to sign, with $x$
the repeated input and $s$ single-read.

If $x$ is outer, $s$ must be inner: otherwise all three inner
inputs form a witness triple outside the cone. If $x$ is inner,
$s$ must be outer: otherwise both outer inputs and the other
single-read inner input form a witness triple outside. In either
case a witness triple entirely outside the cone would require a
toggler with at most two unfolded occurrences to fill three contexts.

Now choose probes $p,q$ and a fifth input $u$ as follows.

* If $x$ is outer and $s$ inner, take the other two inner
  inputs as probes and the other outer input as $u$.
* If $x$ is inner and $s$ outer, take the other outer input and
  either remaining inner input as probes. Let $u$ be the last inner input.

In both cases, on the rows $u=1+x$, the cofactor in $p,q,s$
is ordinary majority. For every setting of $x$ on those rows,
all three unary contexts at the probe LCA are bijections,
with offsets determined by $s$ and the fixed LCA truth table.
Each of the offsets toggles with $s$. The three-context argument
therefore puts one copy of $H$ in each context: those are the
only occurrences that can supply $s$.

Compare two majority rows with $(x,u,s)$ complemented
simultaneously, leaving the probe arguments free. Both rows
satisfy $u=1+x$ and the value of $H=x+s$ is identical, while
each of the three required offsets changes. Thus each context
must also contain the remaining raw read of $x$ or the single raw
read of $u$. These leaves lie in disjoint contexts and provide
only two positions for three required changes. This is a
contradiction, excluding the fanout-three case.

The two fanout-two case is separate. An earlier branch can
duplicate a probe in the ancestor cone of the final shared
gate, as discussed in PAIRTWO.md.
