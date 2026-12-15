# Cost accounting for the tight AND case

Assume a single-control projection with zero slice sorting the three w-bit words a,b,c and one slice returning min(a,b), max(a,b), c. Assume exact one-class loss and the live-at-zero AND shape from CoreAnd, so the unique raw reader is a signed AND of ¬t and a signed independent partner. On the domain D given by a=b>c, the signed partner is one. The reader's ordered pair of zero- and one-slice values is therefore fixed on D. Normalize classes modulo complement as in L1WIDTH.

## Distinct sources feeding the active gates

Call a wire active if its two values differ on at least one row of D. Take the active min and max output gates, and recursively include their active parents up to the reader. The median is inactive on D. Every active gate in this subgraph, other than the reader, has an active parent, and none directly reads raw t because the reader already accounts for the unique loss. Form a list of the *distinct* inactive parent wires of these included gates. The reader itself needs no input from this list. Let s be the number of nonliteral, non-median wires on the list, omitting constants. Let ℓ be the number of distinct coordinates of a and c supplied by the listed literals and median bits together. The duplicate word b=a and median bits already represented by literals count only once.

The values of these s+ℓ sources determine both slices of every active gate in the subgraph. Indeed, inactive source values specify diagonal pairs, the reader pair is fixed, and the remaining gate pairs follow in topological order. Every min or max bit is active for w≥1, since one can choose a and c differing in that bit only with a>c. The min/max pairs on D recover both a and c. Consequently the source-value map is injective on D and requires s+ℓ ≥ ceil(log₂((4^w−2^w)/2)) = 2w−1 for w≥2.
In particular, whenever ℓ≤w, there are at least w−1 distinct nonliteral, non-median inactive sources. This argument charges each source once even when it feeds several active gates. An inactive wire on D may still depend on t on other rows.

The same argument with records for first min/max gates also sharpens the active-gate count on D. Each dependent non-output gate other than the reader can introduce at most one bit, and each first min/max gate introduces at most one. The reader contributes zero. Thus the number of counted active non-output gates with one active parent, excluding the reader, plus the number of first min/max gates with one active parent is at least 2w−1. This recovers at least w−1 such surviving non-output gates without claiming an additional loss.

## Exchange criterion and remaining barrier

A valid exchange in the zero sorter must work on all low assignments and preserve an acyclic derivation. One sufficient condition is a replacement for each live consumer of a proposed deleted class, expressed by a binary table on earlier retained wires and agreeing with that consumer on the whole zero slice. Updating those gates then preserves their functions and all downstream outputs, and deletes the class unless it is an output. Optimality excludes such a replacement scheme. The one slice instead supplies identities for a different output task, and identities restricted to D do not meet the whole-slice equality condition.

The distinct-source argument does not force ℓ≤w. Up to 2w coordinate sources can enter the active subgraph, because both a and c remain free. Nor does an extra source, when forced, establish redundant work: it may be a useful class of an optimal zero sorter and can be shared with output cones. The sampled width-one observation in chain27 that the apparent waste can be t-free also cautions against designating the first surviving dependent class as removable. The remaining gap is a global exchange, or a cost lower bound for the required independent sources that separates their contribution from the classes necessary to sort the zero slice.

## Enlarging the domain to account for all three words

There is a second bound on the larger domain E where c < max(a,b). The reader pair is still fixed, since the maximum word must change. All three ranks are active at every bit on E. For minimum and maximum use the witnesses from D. For median take a=c=0 and b with just the chosen bit set. Build the active subgraph from all three ranks, stopping at the reader. Ignore constant-on-E sources, including the reader's partner.

Let r count distinct raw low coordinates on this boundary and s_E count distinct nonliteral source classes modulo complement, both measured before identifying any wires that happen to agree on E. The boundary determines the entire output tuple at control one by topological evaluation. This tuple contains min(a,b), max(a,b), c. With m=2^w there are exactly

    sum over 0 ≤ j < m of (j+1)j = (m³−m)/3

possible tuples, by fixing max(a,b)=j. This number exceeds 2^(3w−2) for w≥2. Hence r+s_E ≥ 3w−1. In particular, if u=3w−r low literals are absent from this boundary then at least u−1 nonliteral sources are needed.

Since D is contained in E, each of the w−1 active survivors counted on D is active on E. The s_E sources are inactive on E and distinct from those survivors and the 3w output classes. The nonliteral independent partner is constant on E and was omitted. Under exact one-class loss all of these classes outside the reader survive distinctly. Thus the zero-slice sorter contains at least 3w+(w−1)+s_E+1 = 4w+s_E classes. This is a disjoint count, but the raw input contribution can still leave s_E small. The argument gives no contradiction to optimality.
