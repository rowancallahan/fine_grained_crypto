# Pair deletion with auxiliary inputs

`PairKillOpen` quantifies over all SL families containing the pure pair
chain. It requires a restriction that leaves a pure chain of weight exactly
four less. Tying either polarity of an actual pair level is sufficient for
this residual-shape condition. Losing four classes remains a separate
requirement.

## A four-class certificate

Fix a level with variables $a,b$ and one of its tying assignments. A
two-essential-variable gate whose parents are raw literals and include
$a$ or $b$ becomes trivial. Count classes, so a gate on both is counted
once, and signed copies of a gate are counted once. Four distinct such
classes suffice, regardless of later uses or auxiliary inputs. More
generally, three distinct such classes suffice if a fourth class has the
same restricted image, up to complement, as a class outside those four.
This fourth class need not become trivial. It suffices to delete the four
from the image construction, retaining the outside representative. Each
remaining class supplies at most one nontrivial image class, since
restriction respects complement and preserves triviality.

For a one-level chain there is a useful specific certificate. If the family
has three distinct raw-literal reader classes incident to its pair, then
any tying assignment loses at least four classes. The output depends on
all three essential variables of the majority gadget, so it is distinct
from the three readers. On a tie the output is the tail literal and
therefore supplies the fourth loss. This argument includes nonminimal
families and allows the readers to use auxiliary literals.

## What masking can and cannot hide

Adding junk gates to an existing SL family cannot defeat a successful
restriction. For a fixed restriction let $A$ be the counted classes of
a subfamily and $D$ the added counted classes. The new restricted family
has at most the old restricted count plus $|D|$. Thus the loss is
monotone under inclusion, independently of how the added gates are
derived. Lean formalizes this as `restriction_loss_mono` in
`AstraPairKill.lean`. A counterexample using auxiliary variables needs a genuine
alternative derivation of the chain, rather than padding a working ripple.

A shared XOR mask on the three inputs of a one-level majority gadget
illustrates a further obstruction. Write the signed inputs as $x,y,t$
and tie the comparison by setting $x\ne y$, so the majority passes
$t$. Put $X=x\oplus z$, $Y=y\oplus z$, and $T=t\oplus z$ for a fresh variable $z$.
Self-duality gives
$\operatorname{maj}(X,Y,T)=\operatorname{maj}(x,y,t)\oplus z$. If a family contains
these encodings, the encoded majority $M$, and its decoded output $F$,
then a tie loses four classes even before counting any gates used to
compute $M$. The classes $X,Y,F$ become trivial, and $M$ merges
with $T$. Before restriction the five classes are distinct by their
essential supports, respectively $\{x,z\}$, $\{y,z\}$, $\{t,z\}$, $\{x,y,t,z\}$, and $\{x,y,t\}$ for $X,Y,T,M,F$. Thus an XOR mask that
commutes with the gadget does not hide the loss. The same count works
for a bottom level with a literal tail in a longer derivation that
contains these five classes.

Neither certificate handles a general representation with different
masks, or one whose internal functions never separately expose an
encoded majority. Conversely, a lower bound proved for an optimum
alone would need an argument that finds a good restriction in every
family, or a weaker induction statement. Inclusion monotonicity only
transfers a certificate when the working subfamily is actually present.
No counterexample or general proof follows from these cases.
