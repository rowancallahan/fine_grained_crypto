# Fanout constraints beyond the first nonlinear gate

Assume a seven-class normalized, trimmed derivation of the canonical
five-input nested majority. It has exactly seven counted gates by
the unconditional bonus bound. All five raw inputs occur. Every
gate has two incoming edges from distinct parent classes, without
constants: a constant or two signed copies of one parent would
give a trivial class or an earlier class. Each of the twelve nodes
except the output has at least one outgoing edge. Thus
$$\sum_{v\ne\mathrm{output}}(\operatorname{outdeg}(v)-1)=14-11=3.$$
This counts raw input repetitions and internal branches together.

## Nonlinear readers of raw inputs

The controlling-value argument applies to **any** nonlinear gate
$G$ with raw parent $x$, not just the first nonlinear gate. It
cannot be the output: controlling $x$ would make the output
constant, whereas every single-coordinate residual is nontrivial.
Thus $G$ has a child. Fixing $x$ to its controlling value kills
$G$, its children, and any other direct raw reader of $x$,
counted by topologically bypassing copies as in PAIRFIRST.md.
The two-loss cap forces one child and allows no other reader of
$x$ except possibly that child. In that exception the child
reads $x,G$ and is the only consumer of $G$, so it can be replaced
by a binary gate on $x$ and the other parent of $G$. This removes
one class regardless of the original truth table of the child.
The resulting six-class derivation would contradict the
unconditional seven-class lower bound.

Consequently every raw input read at a nonlinear gate has a
unique reader, and that gate has fanout one. All readers of any
repeated raw input are XOR-type. Each raw input occurs at most
twice: fixing it makes every direct reader a constant or a copy
of an earlier parent, so three distinct readers would imply
three lost classes. Therefore if $r$ raw inputs repeat, exactly
$r$ of the three excess edges occur at raw inputs and $3-r$ at
internal gates. Also $r\ge1$: if both inputs of the first XOR
occurred only there, the output would factor through the first
gate on that pair, violating the three-subfunction property.

## Consequences for the remaining budgets

By PAIRAFFINE.md, a seven-class derivation must have at least
three nonlinear gates and therefore at most four XOR gates.
Let $R$ be the set of repeated raw inputs. Its members account
for $2r$ XOR parent positions. No two of those positions can
be the same raw variable within a gate.

* If $r=3$, the internal circuit has no fanout above one.
  The whole derivation is a binary formula with eight raw
  occurrences, exactly three of the variables occurring twice.
  In particular, if the formula has only three XORs, all six
  XOR parent positions must be repeated raw variables, and
  hence every XOR is a bottom gate on two raw variables.
  Their three unordered pairs must be distinct, because two
  XOR gates on the same raw pair have the same class. Each
  repeated variable occurs twice, so these pairs form the
  triangle on the three repeated variables. The formula would
  then use those variables solely through their three
  pairwise XORs, which are invariant under simultaneously
  complementing the three variables. This is impossible:
  for any three-coordinate subset, take a row with those
  coordinates zero and the others chosen so flipping that
  subset changes $F$. If both outer variables are flipped,
  set all other inputs zero. If exactly one outer variable
  is flipped, keep the other outer variable one and set all
  inner inputs initially zero. If no outer variable is
  flipped, set the outer variables opposite. Thus $r=3$
  requires exactly four XORs and three nonlinear gates.
* If $r=2$, there is only one internal excess edge. Any
  nonlinear reader of a raw variable has fanout one, so this
  sole branch has to occur at a gate outside that type.
* If $r=1$, the first XOR uses the repeated input and a
  single-read raw variable. After either fixing of the
  repeated input there are exactly five residual classes.
  The first XOR must never be used with that single-read
  input as another raw parent, which would already violate
  its unique read. The two internal excess edges can occur
  at one fanout-three node or at two fanout-two nodes.

For an additional constraint when $r=3$, every one of the three
nonlinear gates has at most one raw parent. A nonlinear gate
on two raw parents would be their common exclusive reader,
again contradicting the three-subfunction property. This
same exclusion holds for any $r$.

For a nonlinear sole reader with partner $L$, the support of
the derivative in the raw input lies in the enabling set of
$L$. The partner is independent of the raw input by
topological order and uniqueness of the reader. This gives
the affine tests in PAIRAFFINE.md whenever the partner is
affine, and excludes outer raw inputs in that case. A later
nonlinear partner may meet the support constraint, so it
cannot be excluded by affine-span reasoning alone. The
remaining cases are the four-XOR formula at $r=3$ and the
limited-branching derivations at $r=1,2$.

## Counting XORs by components

In fact at least $r+1$ XORs are necessary. Form a simple graph on
the repeated variables with one edge per XOR reading two of them.
There are no duplicate pairs in a normalized family. Degrees are
at most two. A cycle would use up both reads at every one of its
vertices. Flipping all its variables would preserve every gate,
contrary to the three-coordinate argument above (a cycle here can
only have length three). Hence the graph is a forest. With $k$
components including isolated vertices, it has $r-k$ edges. The
remaining $2r-2(r-k)=2k$ reads occupy distinct XORs, giving at
least $r+k$ XORs in total. Thus for $r=2$ three XORs require a
shared raw pair, and for $r=3$ four XORs require a path on three
vertices with a separate further XOR for each endpoint.
