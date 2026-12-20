# The four-XOR formula case

Assume three raw inputs repeat in a normalized seven-class
derivation. By PAIRFAN.md the derivation is an eight-leaf formula
with four XOR gates and three nonlinear gates. Let the repeated
inputs be $x,y,z$ and the single-read inputs $p,q$.

## A three-variable restriction

For any choice of the two single-read variables $p,q$, fix two of
the repeated inputs so the function becomes $\\operatorname{maj}(p,q,t)$
with $t$ the remaining repeated input.

* For two outer variables, fix two inner bits to opposite values.
* For two inner variables, fix the two outer bits to opposite values.
* For one of each, fix the two other inner bits to opposite values.

In each case a majority with opposite fixed bits copies its third bit.
Keep the original formula tree under restriction, without simplification.

## Three occurrences are necessary

Let $G$ be the lowest common ancestor of the two leaves $p,q$.
The left and right subtrees (ordered to put $p$ on the left) and
the context above $G$ with its result replaced by a hole partition
the leaves into three disjoint regions. For fixed $t=i$ the output is
$$C_i(G(A_i(p),B_i(q))).$$
Here $A_i,B_i,C_i$ are unary maps. All three are bijections for
each $i$, since the output depends on both $p$ and $q$ for each
fixing. The gate $G$ is fixed across the two rows.

At $i=0$ the output is AND, with a unique one at $(1,1)$.
At $i=1$ it is OR, with a unique zero at $(0,0)$. Input bijections
only permute table entries. Hence $G$ has a unique minority entry
and the output bijection must change to switch its value from one
to zero. The location of that same entry gives
$$ (A_0(1),B_0(1))=(A_1(0),B_1(0)). $$
Thus both input bijections change too. Each of the three regions
must contain a leaf $t$, since otherwise its unary map would be
unchanged. This contradicts the two-read cap.

This excludes $r=3$ independently of the XOR budget. For $r=1,2$
an internal gate can have multiple consumers, so unfolding into a
formula need not preserve the raw occurrence counts.
