# Ordered pair intervals for CHECK(n,w)

For k ≥ 1 independent comparisons of positive widths sᵢ, their AND costs at least Σ(3sᵢ−2) + k−1 classes. AstraAndChain.lean proves this in independent_LEG_conj_lower and gives the circuit version in independent_LEG_conj_size_ge. The following reduction from CHECK is a paper argument for n ≥ 2 and w ≥ 1.

Choose k ≤ floor(n/2) with k ≤ 2^(w−1). Fix the first n−2k words to zero. For the remaining adjacent pairs use the leaves in order of a full binary prefix tree of height ≤ w−1. Fix both keys of pair i to its prefix of length dᵢ, leaving sᵢ = w−dᵢ suffix bits free. The leaves partition the entire key range into contiguous nonempty intervals. Checking sortedness now amounts exactly to this conjunction.

Every fixed bit costs at least one class, in any fixing order. For each bit we give a sorted row respecting **all** fixed bits that fails after flipping just this bit. The rows may differ. Each such witness survives every earlier restriction. The fully restricted function already depends on at least two suffix bits, so the current output is always nontrivial and kill_one applies.

* For a leading zero word, set the first pair equal to zero as well. Raising a leading word breaks order with its successor.
* Within a pair, start with equal keys. Raising the first or lowering the second breaks their order.
* To lower the first key by flipping a prefix one, set the pair to its interval minimum L. Then L>0 and the preceding pair can equal L−1. The decrease is at least two, so order fails.
* To raise the second key by flipping a prefix zero, set the pair to its interval maximum U. The next pair can equal U+1. The increase is at least two.

All unmentioned pairs can be constant in their own intervals. Thus the bound is

    (n−2k)w + 2Σdᵢ + Σ(3(w−dᵢ)−2) + k−1
      = nw + k(w−1) − Σdᵢ − 1.

Take h = ceil(log₂ k) and merge 2^h−k disjoint sibling pairs of leaves in the complete height-h tree. Then Σdᵢ = kh − (2^h−k). This saves 2^h−k gates in the bound relative to uniform prefix length. For k=1 and k=2 the formulas recover (n+1)w−2 and (n+2)w−5. For k=3 the paper bound is (n+3)w−9.

To choose k, splitting a leaf at depth d increases the depth sum by d+2 and the bound by w−d−3. The balanced trees above grow by splitting a shallowest leaf each time, so the increments never increase. For w≥3 one maximizer among these trees is k = min(floor(n/2), 2^(w−3)). For w≤2 use k=1.
