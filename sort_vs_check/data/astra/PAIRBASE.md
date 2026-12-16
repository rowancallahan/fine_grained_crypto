# One-level pair deletion with auxiliaries

Write the output as $F=\operatorname{maj}(x,y,z)$ after absorbing the
signs of the three essential inputs. For weight four the residual may be
a literal, so fixing **any** two signed inputs to opposite values is
admissible. For each pair the cofactors include constant zero, constant
one, and the third literal. In particular the two raw inputs cannot
enter the derivation solely through a single binary gate on those two
inputs. This is the one-level instance of `Ch.threeSub`.

## The raw-reader reduction and its hypothesis

Use a normalized derivation, using trivial wires as raw literals or
constants. Suppose every one of the three essential inputs has a
two-essential-variable gate on that input and another raw literal.
For each essential input $x$, let $R_x$ contain the classes of all
such readers of $x$. If every opposite-pair restriction loses at
most three classes, then $|R_x\cup R_y|\le2$ for every pair: all
these readers become trivial and the output, which is distinct
from each of them, also becomes trivial.

A nonsingleton reader set forces a star. Indeed, if $|R_x|=2$,
both other reader sets are nonempty subsets of $R_x$. Each gate
in $R_x$ can read at most one other raw input, so the two gates have
supports $\{x,y\}$ and $\{x,z\}$. Fix $y,z$ oppositely. The two gates
become literals of $x$ or constants. This gives only the same two
reader losses and the output loss. Consequently this counting step
by itself does **not** rule out $|R_x|=2$. To exclude that pattern one
needs an additional loss or a restriction on how $y,z$ are read.

A useful stronger hypothesis is that **all** direct reads of each
essential input are by gates on two raw literals. Under this hypothesis
the two-gate star above is impossible. The leaves $y,z$ each have just
one reader, say $G(x,y)$ and $H(x,z)$. At each value of $x$ the function
of $y,z$ is either their AND or their OR, and hence depends on both.
Thus both columns of each reader (fixing $x$) are nonconstant, so both
readers must be XOR-type. Fix $x,y$ oppositely. Now $G$ is constant,
$H$ is a literal of $z$, and $F$ is a literal of $z$. Any remaining
gate depends only on $G,H$ and auxiliary inputs, since there are no
further direct essential-input reads.

In the original
derivation, the output would factor through $G,H$ and the auxiliaries.
But the simultaneous complementation of $x,y,z$ preserves both XOR
readers and the auxiliaries while changing the majority. Thus the
star cannot exist under the stronger hypothesis. The same argument
excludes the star whenever its two gates are the exclusive channels
out of the three essential inputs.

Under that hypothesis the remaining case indeed has one reader
per essential input, and no shared reader, by the three cofactors
above. Each sole reader has an auxiliary raw literal as its partner.
For each value of the partner, the reader must transmit its essential
bit. Otherwise fix that partner and take the other two essential
bits opposite: the output should copy the essential bit, but the
circuit would have no channel for it. Binary truth tables with both
columns nonconstant are XOR-type or ignore the partner. The latter
would be a trivial wire. Hence all three readers are XOR masks.

## Equal assignments and a final XOR

The constructor `Ch.triv` admits constants as well as literals.
Thus setting any two signed inputs to the **same** value is also
admissible at one level. Suppose the pair has two distinct raw-reader
classes that become trivial, and the majority output is an XOR-type
gate whose two parents both stay nontrivial under such an assignment.
The parents are distinct classes before fixing, since otherwise the
output would be constant. Since the output now is constant, the parents
merge up to sign. Neither parent is one of the two reader classes or
the output, which all restrict to trivial functions. This gives four
losses. In particular, expressing the majority in XOR sums of cross
products of shares does not suffice to evade deletion: if the final
summand stays nontrivial under an equal assignment, so does the
other parent of the final XOR, and this certificate applies when the
two raw-reader losses are present. Equal assignments need not have the
required residual chain shape at higher weight.

## What happens at the next gate

If two single readers share an auxiliary pad, a binary gate combining
them directly becomes trivial under fixing that pair: both parents
then are signed literals of the same auxiliary bit. If this gate is
a distinct non-output class, it supplies the fourth loss, alongside
the two readers and the output. If the two pads are independent raw
auxiliaries, the argument fails even for an XOR next gate. For example
$(x\oplus u)\oplus(y\oplus v)$ restricts under $x=0,y=1$ to
$1\oplus u\oplus v$, a nontrivial class. This local example does not
compute the majority, so it is no counterexample to `PairKillOpen`.
The need to recover the majority while eliminating the pads is the
remaining global constraint even in the exclusive XOR-reader case.

In general, a gate reading an essential raw input can have a nontrivial
second parent. Fixing the raw input can copy that parent up to sign,
which gives a merger if the parent's image survives. Counting several
such readers requires checking the parent and reader collisions
jointly. The raw-reader reduction above does not establish that a
general failing family can be put in the stronger form. Neither a
general one-level proof nor a counterexample is established here.
