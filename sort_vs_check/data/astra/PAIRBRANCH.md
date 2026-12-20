# Two repeated raw inputs and one shared gate

Suppose two raw inputs repeat in a normalized seven-class derivation.
The fanout identity in PAIRFAN.md leaves exactly one internal gate
$H$ with two outgoing edges. Every other internal gate has fanout
one. Unfold the two uses of $H$ to obtain a formula. Its two
identical copies have disjoint positions in that formula.

A single-read raw input occurs once after unfolding if its
reader is outside the cone of $H$, and twice if its reader
is inside. In the following argument the probe inputs are
outside the cone. Having both probes enter $H$ does not by
itself contradict the three-subfunction property, because
$H$ may also depend on the remaining variables.

## A requirement on the three contexts

Choose two single-read inputs $p,q$ outside the ancestor cone of
$H$. They remain single leaves after unfolding. Suppose that,
by fixing the other two raw inputs, the original function in
$p,q,t$ becomes $\operatorname{maj}(p,q,t)$. In the unfolded
formula the lowest common ancestor of $p,q$ is nonlinear, as
their mixed derivative is one in both settings of $t$.
Write its table as
$$ (u+\alpha)(v+\beta)+\gamma $$
with fixed bits $\alpha,\beta,\gamma$. For each value of $t$ the
two input contexts and the output context of this gate are
unary, and the nonzero mixed coefficient forces all three
to have slope one. Thus the two input contexts are
$p+i_t,q+j_t$, and the output context is $w+k_t$. Expand
the polynomial. The coefficients of $p$ and $q$ are
$j_t+\beta$ and $i_t+\alpha$, respectively, and both toggle
with $t$. Hence $i_t,j_t$ toggle. The product of the two
effective constants is zero at $t=0$ and one at $t=1$.
The constant of the target majority cofactor is zero at
both values of $t$, so $k_t$ toggles as well.

Therefore each of the three disjoint contexts must contain
an occurrence of $t$. In particular $t$ cannot be single-read,
because it has at most two occurrences after unfolding.
A repeated $t$ must have exactly one of its two original reads
in the ancestor cone of $H$. With neither in the cone there
are only two occurrences. With both in the cone all
occurrences belong to the two copies of $H$, each wholly
in one of the three contexts since $p,q$ lie outside both
copies. Thus in either case at most two contexts can react
to $t$. With exactly one read inside, the two copies and the
outside read must occupy three different contexts. This is
a constraint on location, not just on the unfolded leaf count.

## Applying the requirement

A witness triple is either the two outer variables with one
inner variable, or the three inner variables. Fixing the
other two oppositely yields majority on the triple. Any two
single-read inputs outside the cone that belong to such a
triple can act as probes, with the third input as $t$.

* If the three single-read inputs themselves are a witness
  triple and at least two are outside the cone, the case is
  impossible by the single-read bound on $t$. This covers
  repetitions on two inner coordinates or on both outer
  coordinates under that cone-location hypothesis.
* If the repeats are one outer and one inner and all three
  single-read inputs are outside the cone, use the remaining
  outer variable and either single-read inner variable as
  probes to force the repeated outer variable to split its
  reads across the cone. Use the two single-read inner
  variables as probes to force the same split for the
  repeated inner variable. Both requirements hold for the
  same shared gate $H$.

## Two probes inside are impossible

If two single-read inputs are in the cone, take them as probes
and choose any witness triple containing them. Their lowest common
ancestor in the formula for $H$ has two disjoint input subtrees
whose internal gates have no other consumers. The rest of the
circuit, even with sharing, is a unary context on that ancestor
after fixing all non-probes. By PAIRFORM.md all three maps must
change when $t$ changes. This requires a separate original read
of $t$ in each input subtree and a third elsewhere, impossible.
This argument also works for a shared root of higher fanout.

Thus at least two probes are outside. The witness-triple case
above leaves only mixed repeats. For any two outside probes
$p,q$ let $t$ be the repeated variable completing their witness
triple, $u$ the other repeat and $s$ the remaining single-read
input. The target is majority on $p,q,t$ whenever $s$ and $u$
are opposite. When they agree the mixed coefficient in $p,q$
vanishes. Indeed for two inner probes the outer inputs then agree,
and for mixed probes the two other inner inputs agree.

## Exactly one single-read input inside

Here $s$ is inside. Fix $u$. On the majority rows the two copies
of $H$ and the outside read of $t$ occupy separate contexts.
Each context therefore has only one varying parameter besides
its unary argument, either $H$ or $t$. Both values of each
parameter occur on the majority rows, since each map changes
as $t$ changes. Both settings give bijections. Consequently
even at $s=u$ all three maps are bijections, preserving the
nonzero mixed coefficient of the meeting gate. This contradicts
the vanishing coefficient.

## All single-read inputs outside

Both repeats split their reads as shown above. Thus $H$ has
just two leaves and is $t+u$ up to sign by the XOR reader rule.
In the three contexts the parameters are respectively $H,H,t$,
with $s$ and the outside read of $u$ still to place.

On all majority rows each unary bijection is uniquely determined
by $t$ and the fixed meeting table. Indeed the minority position
and value determine the three bijections as in PAIRFORM.md.
Each context receiving $H$ must therefore also receive $s$ or
the outside read of $u$. Otherwise complementing $s,u,t$ together
would preserve its parameter while requiring its map to change.
So these two contexts receive one additional leaf each.

Each pair $(H,s)$ and $(H,u)$ ranges over all four settings on
the majority rows, and the third context sees both values of $t$.
Again every possible context is bijective even when $s=u$, a
contradiction. This excludes two repeated inputs.
