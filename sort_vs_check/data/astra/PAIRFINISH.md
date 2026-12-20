# Excluding the two-branch, one-repeat case

Use the normalized seven-class derivation and notation of PAIRTWO.md.
There is exactly one repeated raw input $x$, and the two internal
fanout-two gates are $H,J$ in topological order. The earliest shared
gate is $H=x+s$ up to sign, with $s$ a single-read raw input. Cut at
$H$ and treat its value as an extra input to the remaining DAG.
The raw inputs still present there are the second read of $x$ and
the three single-read inputs other than $s$.

## At least two single-read probes lie outside the cone of J

Suppose two of those three inputs, $p,q$, are in the cone of $J$.
After cutting at $H$ the cone of $J$ is a formula, with $p,q$
occurring once each. The cut may have two occurrences of the value
of $H$. Choose a witness triple with probes $p,q$ and toggler $t$,
as in PAIRFORM.md. At fixed values of the nonprobes, all
dependence of the output on $p,q$ is through $J$. The LCA of $p,q$
in the cut formula for $J$ is nonlinear. The maps along its two
input contexts and its output context must be bijections and
their three offsets are forced by the AND or OR cofactor.
In the output context, the DAG beyond $J$ is a unary Boolean
map on $J$ once the nonprobes are fixed, even though $J$ is
read twice. This unary map is part of the output context.

If $t$ differs from $x,s$, change only $t$ between the two
witness rows. The cut input $H$ does not change, and there is
only one raw read of $t$. It cannot change all three contexts.
To justify the disjointness here, both input subtrees at the LCA
are exclusive because all internal gates below $J$ have
fanout one after the cut. A raw read in one of those subtrees
cannot also serve the other input context or the output context.

If $t$ is $x$ or $s$, write $u$ for the third single-read
input other than $s,p,q$. The omitted pair is then $u$ and
the other member of $\{x,s\}$. We can toggle $x,s,u$
simultaneously while keeping the omitted pair opposite,
so both parameter settings remain witness rows.
This preserves $H=x+s$ and changes the required offset of
each context, since $t$ toggles. Only the second raw read of
$x$ and the read of $u$ can supply changes in the cut DAG.
Again they cannot change three disjoint contexts. This
excludes two probes inside the cone of $J$.

## The two outside probes

Choose two of the three single-read inputs other than $s$
outside the cone of $J$ as probes $p,q$. After cutting at
$H$ and unfolding $J$, each is a single leaf. Let $u$ be the
third single-read input other than $s$. The witness toggler
cannot be $u$: it would change at most two leaves after
unfolding, and would leave $H$ fixed. In particular the probes cannot
both be outer: then choosing the remaining single-read inner input
$u$ as toggler gives a witness triple. For the remaining probe
types the witness toggler must be $x$ or $s$.

Across the same simultaneous complement of $x,s,u$ on the
majority rows, the cut leaves for $H$ stay fixed and the
only changed raw reads are those of $x,u$. If neither
read enters the cone of $J$, there are at most two changed
positions. If both enter it, the two copies of $J$ occupy
at most two contexts, since neither contains a probe.
Thus exactly one read, denoted $v\in\{x,u\}$, enters the
cone of $J$. The two copies of $J$ lie in different
contexts, and the other raw read, denoted $v'$, lies in the
third context. No context can use a probe other than its
own unary argument. The only further parameters are the cut
leaves for $H$.

At least one read of $H$ enters $J$. Otherwise, after the
cut its only possible raw argument is $v$, making $J$ trivial.
Consequently at most one read of $H$ remains outside $J$.
At least one of the two contexts receiving a copy of $J$
therefore sees only $J$ as a parameter. Its offset changes
with $t$ and is fixed for each value of $t$ on all majority
rows. Since this offset depends on a single bit $J$, both
values of $J$ occur and $J=t$ up to a fixed sign on those rows.

## Coverage contradicts the other cofactors

The majority rows are parameterized by the four independent
choices of $(x,s)$, with $u$ opposite the member of
$\{x,s\}$ other than $t$. On these rows, $(J,H)$ takes all four
values: $J=t$ up to sign and $H=x+s$ up to sign, and the
pair $(t,x+s)$ is invertible in $(x,s)$ for either $t=x$
or $t=s$. Similarly $(v',H)$ takes all four values, because
$v'$ is either $x$ or $u$, and on the majority rows $u$ is
a signed raw coordinate in the pair $(x,s)$.

Thus any context receiving $J$ sees every possible choice
of its parameters on the majority rows, even when it also
receives $H$. Likewise the context receiving $v'$ sees all
parameter settings. Each is a bijection throughout those
rows, and consequently is a bijection for every parameter
setting, including when the omitted pair agrees. The LCA
is nonlinear, so its output then still has mixed coefficient
one in $p,q$.

In fact that mixed coefficient vanishes when the omitted
pair agrees. For inner probes the omitted pair is the two
outer coordinates. For mixed probes it is the other two
inner coordinates. This contradicts bijectivity on the
equal-omitted rows and excludes the two-branch pattern.
