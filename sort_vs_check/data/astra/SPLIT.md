# First branching vertices give 4w−2 for two comparisons

Paper proof of TwoCmpNoShareOpen 0, pending Lean review. This uses the proved baseline 2w−1 per comparator. It leaves TwoCmpNoShareStrongOpen and the true direct-sum question open.

## General lemma

Take a Boolean DAG with m essential inputs, g live gates of fan-in at most two and r output ports. Prune dead gates and count each output port as a separate sink edge, even if its source feeds gates too. Count pins with multiplicity. Every input and live gate has outdegree at least one. Thus

    sum_v (outdegree(v) − 1) ≤ 2g + r − (m+g).

Here v ranges over essential inputs and live gates. Extra live input vertices can only strengthen the inequality.

Suppose S is a set of input bits such that

1. Each bit influences at least two output coordinates, possibly on different rows.
2. For every pair of distinct bits in S, fixing every other input suitably leaves at least three distinct output tuples as those two bits vary.

Then g ≥ m + |S| − r. Indeed, from each bit follow its unique outgoing edge until the first vertex of outdegree at least two, allowing the starting input itself. This vertex exists by (1), since dependence implies a path to the port. Every path from that bit to any output passes through this vertex. If two bits choose the same vertex, fixing all other inputs makes the entire tuple a function of that one Boolean value. To see this, replace the vertex by a fresh input and delete its incoming edges. Neither bit has a remaining path to a port (if the vertex itself is an input, its old value is replaced). This contradicts (2). The chosen vertices therefore contribute at least |S| distinct units to the sum. Free signs on edges make no difference.

## Adjacent comparisons

For w ≥ 1 all 3w inputs are essential to ([a≤b],[b≤c]). Each bit of b influences both outputs, witnessed by comparing 0 and its bit weight against a=1 and c=0. For weights u<v of any two b bits fix the other b bits to zero, a=1 and c=u. The values b=0,u,v give (0,1),(1,1),(1,0). Taking S to be all b bits gives 3w+w−2 = 4w−2. Width zero is trivial by truncated subtraction.

The same argument gives (2n−2)w−(n−1) for the n−1 adjacent comparisons on n≥2 keys. Take all interior bits. Two bits of different interior keys can be tested independently by the edge immediately to the left of the earlier key and the edge immediately to the right of the later key, with outer neighbours fixed to 1 and 0 respectively. These two tests give four tuples.

## Three pairwise comparisons and order codes

For E3 take S to be all 3w bits. Each affects two comparisons. For two bits of the same key, use the adjacent-comparison witness for the middle key. For the first key compare its values 0,u,v to the two constants 0,u. For the last key use 1,u+1 as the two left operands (u+1 ≤ v).

For different keys i<j vary each from zero to its chosen bit weight. Fix the remaining key to 1 if it precedes j, otherwise 0. Its comparison with j detects the bit of j. When j is zero the comparison i≤j detects the bit of i. This gives at least three tuples. Hence E3 costs ≥6w−3.

Even a different three-bit encoding that determines stable order satisfies (2), because it must distinguish different E3 tuples. For (1) in an arbitrary encoding, each individual bit can change two comparisons but might change only one code coordinate. Instead bound the exceptions. Any input reaching only one port can be assigned that port. Two such inputs cannot have the same port by (2). Thus at most three inputs lack a first branch, giving ≥6w−6 for arbitrary three-bit codes. More generally with r ports the bound is 6w−2r. This argument requires the code to determine the tie-broken order on all rows.
