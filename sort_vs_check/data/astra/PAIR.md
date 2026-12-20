# Two adjacent comparisons with a shared middle key

Let the outputs be [a≤b] and [b≤c] for unrestricted w-bit words. Count nontrivial classes modulo complement. The argument below uses the one-loss restriction principle used in AstraTight. It applies without assuming a circuit is optimal.

## Fix an outer key

Fix the bits of a in any order to any prescribed constant. Before each fixing, [a≤b] still depends on the next bit x. Set the other free bits of a arbitrarily, and choose b equal to the smaller of the two values of a obtained by changing x. The result flips. This output is nontrivial: with a equal to the larger value, varying b also changes the result. Thus a normalized derivation has a first nontrivial class depending on x. It reads x directly, up to sign, with an independent other input. Fixing x makes its output unary in that other input, so the class becomes trivial or merges with an earlier restricted class. There is at least one loss at every step. The surviving family still computes [b≤c], so the original size is at least w plus the minimum class cost of a single width-w comparison. In particular it is at least 3w−1, since the comparison depends on all 2w input bits and a fan-in-two circuit with one output needs at least 2w−1 gates to read that many inputs. The symmetric outer fixing of c gives the analogous bound.

At an individual fixing one can count every distinct class whose gate reads x directly, not just the first. Each becomes trivial or coincides with an earlier restricted class, even if that earlier class also merges. Another loss is available when the first output becomes constant and its class is outside this reader set. For example, on the final step of the all-zero fixing of a, this happens if the [a≤b] class is not itself a direct reader. Such an extra gate is not forced by the first-reader argument. Nor can one add the two outer-fixing bounds: after fixing a, the surviving second comparator no longer supplies the original joint problem.

## Exact fixed-middle size

Fix b to the integer d in [0,2^w−1]. The two functions become [a≤d] and [c≥d], on disjoint inputs. Set ν₂(0)=w for this calculation and cap valuations at w. Their essential-input counts are respectively

- r = w−min(w,ν₂(d+1))
- s = w−min(w,ν₂(d)).

Indeed a cut at integer threshold T is insensitive to its last ν₂(T) bits. For every higher bit j, the boundary cuts the block of length 2^(j+1) that contains T. Within that block, a pair differing only at bit j straddles T. More explicitly, if T has residue R in (0,2^(j+1)), choose the offset max(0,R−2^j) in the lower half and its translate by 2^j in the upper half. The threshold endpoints give the constant cases.

After removing constant outputs, prune gates and input wires outside the remaining output cones. The underlying graph has at most one connected component per remaining output. Every essential input occurs in the graph. Counting edges with fan-in at most two gives at least max(0,r−1)+max(0,s−1) gates. This applies to normalized class derivations as well. For the matching upper bound, a nonconstant cut threshold on the essential bits is a nested chain of binary AND/OR operations on literals. Compare the leading bit against the constant's leading bit, which either decides or passes the comparison to the suffix. The final essential bit is a literal. Build the two chains separately.

For interior d, exactly one of d and d+1 is even, so exactly one threshold ignores the least significant input bit. The largest fixed-middle cost is 2w−3 for w≥2, attained at d=1. This is an exact bound for that restricted problem. A stronger bound on sharing in the unrestricted problem would require charging the gates lost when fixing b, or forcing additional reader classes in an outer-key chain.
