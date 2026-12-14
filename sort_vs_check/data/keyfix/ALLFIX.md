# ALLFIX: can one SL family lose <= 2w classes under EVERY extreme key fixing?

Scripts (this dir): `verify_sl.py` (independent checker, copied), `gen.py` (budgeted masked generator),
`d*`-style diagnostics were run inline, `plainvar.py` (plain network variants), `exact22.py` (exhaustive (2,2)).
All numbers below were re-checked with `verify_sl.py` (SL-valid, sorter exact, losses over the 2n extreme fixings).

## Results (max / min over the 2n extreme fixings; 2w in last column)

| (n,w) | best family found | N | max loss | min loss | 2w |
|---|---|---|---|---|---|
| (2,2) | EXACT OPTIMUM (opt_2_2.json, exhaustive) | 9 | 7 | 7 | 4 |
| (2,2) | plain net, `sel` comparator (plain_2_2.json) | 11 | 11 | 9 | 4 |
| (2,3) | plain_2_3.json | 18 | 18 | 14 | 6 |
| (3,2) | plain_3_2.json | 33 | 22 | 18 | 4 |
| (3,3) | plain_3_3.json | 54 | 36 | 28 | 6 |
| (4,2) | plain_4_2.json | 55 | 22 | 18 | 4 |

Fully masked families robust-ish to all 2n fixings (gen.py, no budget, e.g. gen_3_2_1000_1.json: N=863, losses 148..218;
gen_2_3_1000_0.json: losses 213..238) are WORSE than plain by an order of magnitude. With a per-restriction budget
(`slack` = allowed non-output deaths beyond w) gen.py never completes the sorter for slack <= 32 at (3,2)
(fails with `mand failed`; N~50-120 classes already carry loss = cap). The single-key masked families
(adv_3_2_*.json, adv_4_2_0.json) have loss 4 for the designated key but 220-260 (of N~330) for the other keys
(verify_sl.py), i.e. masking one chain does not help the other keys at all.

So the answer to the question is empirically NO for all tested (n,w); best max-loss is the plain network value
(about 3.5-7 w); no (n,w) gets near 2w.


Also: gen_4_2_1000_0.json (masked, no budget) losses 28..102 (N=1762); gen_3_3_1000_0.json losses 39..184 (N=1580);
gen_2_2 cannot be built (mask pool too small, V=4). Plain families remain the best max-loss found for n>=3.

## (2,2) is solved exactly: optimum max-loss = 7 > 2w = 4
`exact22.py` (DFS over class sets, loss is monotone in adding classes, prune by loss + #outputs still to come that die; since
N(rho S) <= 5 = #nontrivial classes of 2-variable functions, N <= B+5 <= 11, so MAXN=12 is exhaustive):
B=4 impossible (also by `lem22.py`), B=5 no, B=6 no, B=7 yes -> opt_2_2.json (N=9, loss exactly 7 under all four fixings, verified).
Dead classes in the optimum (`why22.py`): the 4 outputs; g2 = x1^x0 (same-key pair gate: constant-like under that key);
g3 = x0^y0 (touches both keys, trivial under both); g6 = g2 & ~g3 (descendant of two dead wires, trivial);
(under key1 the symmetric ones: g3, g4 = y1&g3, g5 = y0^g4).  I.e. 2w outputs + 3 more.

## Obstruction analysis

Lemma T (touch lemma, rigorous). Fix rho = (key k := c). If a member g has a direct input equal to a variable x of key k,
g = op(x,u) with u any wire, then g|rho in {0,1,u|rho,~u|rho}: its restricted class is trivial or equals that of u (u a member
or a free variable). By induction along the SL order the images of all "touching" classes lie in the images of non-touching
classes plus trivial, so loss(rho) >= #touching classes (classes none of whose gates is non-touching). Every variable must
feed some gate, so T_k >= ceil(w/2) (a gate can host two variables of the same key, e.g. x1^x0, which then dies only under
that key). The masking chain P_i = P_{i-1}^v_{i+1} realises T_k = w for ALL keys at once (each variable has fan-out 1, plus
the extra gate Q = P_last^v1 to span; put v1,v2 in the same key) -- this is the "w chain links" part of the 2w.

Lemma O. min bits die under every (k:=0^w), max bits under every (k:=1^w): w classes. For n=2 all 2w outputs die under
all four fixings (min -> const / the other key's raw bits; max likewise).

Consequence for n=2 (rigorous, computer-checked for w=2,3 by `lemn2.py`): B = 2w forces every non-output class to survive all
four fixings; by Lemma T non-output gates then have no variable input, so non-output gates see only output wires. Only the
2 MSB outputs (x1&y1, x1|y1) are derivable that way (no surviving non-output class exists at all): the lower bits need
comparison intermediates (x0^y0, x1^x0, borrow/equality chains), which must die. Hence loss >= 2w+1 for (2,2),(2,3);
exactly 7 for (2,2).  Forced-dead function types for n=2: the 2w outputs; same-key pair gates (x_i^x_j); cross-key pair gates
(x_j^y_j, x_j&~y_j: touch both keys, dead under both); and descendants of dead wires.

For n>=3 (not proven, mechanism observed). Budget 2w = w (outputs) + w (touching chain links), so EVERYTHING else must survive
all 2n fixings simultaneously. gen.py (budgeted, caps each restriction at w+slack for non-output deaths) and kadv_all.py die
for the same reason (diagnosed on kadv_all: failed add() calls are collisions ('coll', ~85%) and trivialisations under
restrictions 0,1 = the key holding v1,v2 and the chain-start; with slack 16..32 the loss counter reaches the cap after only
N=50..120 classes, 26-38% of all classes die, versus 0% allowed). The causes:
 (a) chain collisions: P_i == P_{i-1} under every fixing of key(v_{i+1}); so any two gates differing only by P_i <-> P_{i-1}
     (u^P_i vs u^P_{i-1}; P_i&X vs P_{i-1}&X; products of adjacent masks) collide. Masked AND creates the four products
     W_a W_b, W_a m_b, m_a W_b, m_a m_b with masks drawn from the chain, so adjacent masks are hard to avoid.
 (b) const-true collapse (the genuine obstruction): a masked wire W = a ^ m whose TRUE value a is constant under rho
     (key bit itself, comparison/borrow bits g=[k>b] and p_j = g&t_j of every comparator touching key k, the min bits)
     restricts to W|rho = m|rho, the class of its own mask wire. Hence in the masked AND the pairs (W_a W_b, m_a W_b) and
     (W_a m_b, m_a m_b) coincide under rho: 2 more dead classes per masked AND with a rho-constant operand, plus the dead W
     itself. The number of rho-constant true values on the key's path through the network is ~ 2w..3w per comparator
     (g, p_0..p_{w-1}, min_0..min_{w-1}, the key bits), so the masked family loses >> w beyond outputs+chain.
     Forced-dead types per fixing k:=0^w: {w min-output classes} + {w touching/chain-link classes} + {masked copies W of every
     rho-constant true value (comparison chain of key k vs each other key, p_j, min_j)} + {gates whose both inputs are dead
     (descendants), e.g. products of two dead masked wires}.
 (c) smallness of the restricted space is NOT the obstruction for (3,2) (4 free vars, 2^15 classes) but is for (2,2)
     (<= 5 classes): there loss >= N-5.
Empirically no (n,w) tested gets below plain-network losses; the unmasked network loses all gates whose function is
constant/trivial under the key (comparator gates fed by the fixed key and its descendants, ~2/3 of N).

Not found: any family with max loss <= 2w + small for n>=3; also not proven impossible for n>=3 (only n=2 is rigorous).

