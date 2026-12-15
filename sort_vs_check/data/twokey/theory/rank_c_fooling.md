# Strategy (c): fooling pairs / second-derivative tests  (scripts rankc_second.py, rankc_stored.py)

Result: NEGATIVE as a route to 4n-6; two exact facts proved/verified, one refuted claim, and the precise gap.

## Setup
Test = second derivative d_u d_v f (u,v input bits). It kills exactly affine functions, so rank of the test matrix on span(S) = D(S) (all tests) . With tests restricted to those touching layer j (u in layer j, v arbitrary, = ANF monomials |m|>=2 meeting layer j) call the rank Q_j(.).

## Computed on the sorting function (rankc_second.py, n<=4, nw<=12 exhaustive)
* D_out = (n-1)w  (reproduces kl_out.py).
* Q_j(outputs) = (n-1)(w-j)  exactly (j=0 MSB), all (n,w) tested: telescoping, MSB layer sees all (n-1)w, LSB layer only n-1.
* restriction loss of outputs, Z(j,c), c=0,1: n-1 for every j (as in klayer.md).  Hence Q_j(O) >= rl_j(O) but they are far apart for j<w-1: tests count monomials touching layer j, the loss counts only the kernel.
* So fooling tests on outputs give per layer at most n-1 of the 4n-6; the (n-1)-vs-(4n-6) gap (3n-5) is invisible to outputs by construction: the output set is a fixed function, its rank is fixed. Nothing about second derivatives of outputs can force interior classes.

## Proved (new, rankc_stored.py checks it: 0 violations in ~600 circuit-layers)
Lemma U. For any family S and layer j: rlD_j(S;c) <= Q_j(S) (tests meeting layer j on span(S)).
Proof: ker(pi|U)/span(x_u+c : u in layer j) injects into the Q_j-image: if f in U vanishes on Z and all its |m|>=2 monomials avoid layer j then f = g(rest)+affine, f|Z=0 forces g affine, so f is affine vanishing on Z, i.e. in span(x_u+c). Hence rl = dim ker - n <= Q_j.
This is an UPPER bound on the loss; it says tests can only certify what is already there in S, never force S to contain more. (Dual statement for outputs: rl_j(O) <= Q_j(O).)

## Refuted claim
"rl_j(S) >= Q_j(O) (or any function of layer-j fooling tests of O)": false. Circuits with rl_j = 1 at (n=2,w=6) while Q_j(O)=w-j up to 6 (rl-QO min = -4). The telescoping (n-1)(w-j) is not a loss; the loss is local (kernel of the restriction), the tests are global.

## Why interior classes cannot be forced this way, and what is needed
Fooling/second-derivative arguments lower-bound span(S) only through members of S that are functions we know (outputs). A forced interior AND needs a gate-model argument (Schnorr/degree style): degree of layer-j output is (n-1)j+n (phi2.md), so peeling a layer forces >= n-1 ANDs (degree gap, same n-1). Quadratic-form methods (Mirwald-Schnorr: multiplicative complexity of quadratic forms from rank of the associated bilinear forms) also give only the rank of span of nonlinear parts, = D_out again. The remaining 3n-5-K must come from a combinatorial independence argument on the circuit: each forced AND gate must have two inputs whose product is (up to affine) a monomial structure present in an output, and one needs these products to be linearly independent mod span(inputs,1,outputs) -- not derivable from tests on outputs.  Precise failing step: Q_j(O) counts nonlinear directions of the OUTPUT span; intermediate classes are free functions, and a circuit may reuse one AND for many monomials (rank of products of affine functions is not additive), so no test family on f determines the number of distinct AND classes in a circuit.
