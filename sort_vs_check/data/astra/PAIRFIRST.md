# First gate of a seven-class canonical two-pair family

Consider the canonical nested majority on its five coordinates. In
a derivation with at most seven classes, each single fixing loses at
most two classes, by `canonicalTwoPair_fix_loss_le_two`. Normalize the
derivation by keeping the first gate in each nontrivial class and
absorbing signs at consumers. Supply trivial functions by literals
or constants. Trim the output cone. This remains an SL family
containing the output, so the single-fixing bound still applies.
In fact the trimmed family has seven classes, by the unconditional
one-class bonus for the pure chain of weight six. Every gate in it
has two genuine parents in the sense that its Boolean table
depends on both positions. Otherwise its output would already have
the class of a parent or be trivial.

Let the first gate be $g=G(x,y)$ on two distinct raw coordinates
(up to input signs). Every fixing of $x$ leaves dependence on $y$,
and conversely. For example this follows from the explicit
one-pair-one-single residuals, whose four coordinates are distinct
and all essential. To see essentiality directly for these chain
shapes, a single level can be made to copy its tail or to change
when the singled bit changes. A pair level can be tied to copy its
tail, and each of its two bits is essential since the tail is
nonconstant.

## The first gate is XOR-type

Suppose $G$ is not XOR-type. A two-essential-input Boolean table
other than XOR or XNOR has a controlling value for each position:
up to input and output signs it is AND. Fix $x$ to a controlling
value. Then $g$ becomes constant, and every child of $g$ and every
other direct reader of $x$ becomes constant or a signed copy of
its remaining parent. All these classes can be discarded
simultaneously. Indeed, in topological order every discarded image
is trivial or is a copy of an earlier parent image. Following
those copies reaches a trivial function or a class outside the
discarded set. This justifies counting the whole set even when
some of its images merge with each other.

The upper bound of two losses leaves room for at most one class
besides $g$ in the union of its children and the other readers of
$x$. There is at least one child, because the derivation was
trimmed and $g$ is not the output. Apply the corresponding
controlling fixing of $y$. The same child must now be the only
possible other reader of $y$. More explicitly, to force a reader
of $x$ other than $g$, fix **$y$** to its controlling value:
if all paths from $x$ start at $g$, the restricted output would
ignore $x$. To force another reader of $y$, fix **$x$** to its
controlling value. Consequently the unique child must read both
raw inputs as well as $g$, impossible for a binary gate. Hence
$G$ is XOR or XNOR up to signs.

## Necessary conditions in the XOR case

Under either fixing of $x$, the first gate becomes a literal of
$y$. Every additional direct reader of $x$ becomes a constant or
a signed copy of its other parent. The same topological deletion
argument shows there is at most one additional reader of each
of $x,y$. At least one of the two coordinates has an additional
reader. If neither did, the output would factor through the
single bit $g$ on that pair, contradicting the three distinct
cofactors given by the pure-chain three-subfunction lemma.

The extra readers cannot be a shared gate $h$ on the raw pair.
If such a gate exists, its distinct class forces it to be
non-XOR-type. At a controlling fixing of $x$ for $h$, the first
gate is trivial, $h$ is constant, and a child of $h$ copies its
other parent or becomes constant. This is a third loss by the
same topological argument. Such a child always exists in the
trimmed derivation since a raw-pair gate is not the output.

If $x$ has an additional reader, then at **both** values of $x$
there are exactly two losses and the residual has exactly five
classes. More generally after discarding those two classes no
other class can become trivial or merge with another remaining
class. A child of $g$ that reads raw $y$ becomes unary under
either fixing of $x$, so it is impossible when $x$ has another
reader: it is distinct from that reader, as a binary gate
reading $g,y$ does not directly read $x$. The symmetric
statement holds for a child reading raw $x$ when $y$ has an
additional reader. In particular if both coordinates have
additional readers, no child of $g$ reads either of them raw.

The three-subfunction argument alone does not force both raw
coordinates to have additional readers. XOR together with one
raw coordinate is an invertible encoding of the pair, so the
output can factor through those two bits without losing any
cofactors. The remaining question is whether a five-class
residual at both values of the extra-read coordinate can arise
from a single seven-class derivation with these reader
constraints.
