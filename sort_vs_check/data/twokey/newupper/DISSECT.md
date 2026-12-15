# Annealed sorters with fewer gates: verification, dissection, slope, stress

All circuits: class family (annealer, `anneal_n.py`) -> real gate list (`convert.py`: one gate per class, polarity fixed so
outputs are exact, dead gates dropped) -> checked on all 2^(n*w) inputs by independent scalar `check.py`
and by `data/keyfix/verify_sl.py` (sorter_exact=True on the class families). Circuits: `circ_<n>_<w>_N<k>_s<seed>.json`
(wire i*w+j = bit j (0 = MSB) of key i, op table index 2a+b); families: `hit_*.json`.

| (n,w) | gates (verified) | previous best |
|---|---|---|
| (2,3) | 17 | 18 |
| (2,4) | 24 | 25 |
| (2,5) | 31 | 32 |
| (2,6) | 38 | 39 |
| (3,3) | 50 | 54 |
| (3,4) | 72 | 75 |

## (2) The trick (circ_2_4_N24: 24 = 4 SHARED + 9 COMPARE + 11 MOVE + 0 OTHER)
* SHARED d_j = a_j xor b_j: g8..g11 (w gates).
* COMPARE (3w-3 gates): a mux chain s_j = (d_j ? a_j : s_{j+1}) = s ^ (d_j & (a_j ^ s)), 3 gates per bit for bits w-2..0
  (xnor, and/"~a&b", xor; g12-g20 for w=4). The chain state s is "a's bit at the first differing position" (= gt whenever d != 0).
* MOVE (3w-1 gates): p_j = s & d_j (g21-23), min_j = a_j ^ p_j, max_j = b_j ^ p_j; top bit needs only min0 = a0 & ~d0, max0 = d0 | b0 (g24, g28).
* The saving vs the 7w-3 ripple: the standard ripple starts the compare with gt_{w-1} = a_{w-1} & ~b_{w-1} (1 extra gate).
  Here the chain is initialised with the raw wire a_{w-1} (0 gates), because s is only ever used AND-ed with d_j, and when d_{w-1}=1
  a_{w-1} IS the gt value. The first chain step then costs 3 gates for the two lowest bits together (g12 = d2 | ~b3, g13 = b2 & d2, g14 = g13 ^ g12 in (2,4);
  g9,g10,g11 = a1^a2, &d1, ^a2 in (2,3)). The gate that "serves two purposes" is d_j: it is both the swap mask (move) and the select of the mux (compare);
  and the raw input bit a_{LSB} serves as both operand and initial state.
* So the saving is O(1) per comparator (lowest-bit simplification), NOT per bit: compare = 3w-3 instead of 3w-2.
* (3,3), 50 gates (= 3*(7*3-4) - 1): the three comparators each show the same LSB pattern (g12-14, g30-32, g46-48), plus 1 extra gate from cross-comparator sharing of the top-bit gates
  of comparator 1 (g9 = d0 fanout 4, g18 = ~(a0|b0) fanout 4, g24 = ~(a0&b0) fanout 3 feed the later comparators and the outputs). I did not isolate that last gate to a single identity.
  (3,4) = 72 = 3*24 shows only the per-comparator saving (the annealer did not find the extra gate in 112 s).

## (3) Slope (annealer, 4 seeds x ~110 s each for (2,5); 2 seeds for others)
Two-key: w=1..6 -> 2, 9, 17, 24, 31, 38: slope 7, i.e. 7w-4 for w>=3 (constant saving 1 against 7w-3; extrapolation w=7: 45, w=8: 52, not run).
No slope < 7 observed. n=3: 50 (w=3), 72 (w=4): slope 22 per bit ~ 3 comparators x 7 + 1.

## (4) Stress (semk kill' lower bounds, `amort_lib.layer_table`; exact MaxSAT 25 s did not change anything)
Best kill' per layer (layer 0 = MSB): (2,4): [6,7,7,6]; (2,5): [6,7,7,7,6]; (3,3): [18,20,17].
* n=2: conjecture >= 5 holds in every layer, in particular `TwoKeyAM0OpenAdaptive` (some c with top-layer peel kill >= 5): kill'=6 for both c at layer 0.
* n=3: layers 0,1 give 18, 20 but the LSB layer gives 17 (kill = |RC| = 17, tight at both c): the conjectured ">= 18 at n=3" is violated by 1 in the last layer (kill' here is a lower bound; the 17 is not proven exact).
* Isolation (`verify_sl.py` "loss per extreme key fixing"; `iso_lib.py` is not in the repo): (2,4): 18,19,24,24; (3,3): 22..33 (min 22); 4w+4n-10 = 14 for both: all losses are above 14, so no isolation-loss violation.
