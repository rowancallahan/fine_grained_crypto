# Linear-size exact-one-loss construction

Use the construction and zero-image separation of ACTIVE.md, with w≥3, p=min(a,b), z=max(a,b), h=[z>c], l=[p≥c], g=¬t∧h and k=g∧l. Replace each singleton-union comparison preparation by the ripple below. All the mux-to-mux distinctions and the scope exclusions for k, k p_j and k c_j in ACTIVE.md still apply. The resulting family has at most 27w−6 classes before the fixing and exactly one fewer afterward.

## Ripple intermediates

Number bits from the least significant bit. To compare z>c, set the initial carry H₀=z₀∧¬c₀. At each subsequent bit i use four gates

- Dᵢ=zᵢ∧¬cᵢ
- Eᵢ=zᵢ XNOR cᵢ
- Vᵢ=Eᵢ∧Hᵢ₋₁
- Hᵢ=Dᵢ∨Vᵢ

This compares the words through bit i, since a disagreement at i decides and a tie passes through the shorter comparison. For ¬l=[c>p] use the same recurrence with c,p in place of z,c. Complementation of a wire is free at the level of classes and can be absorbed into the truth table at its consumer. In particular the normalized equality class is XOR. All normalized mixed ripple classes are zero on the full diagonal p=z=c.

The eight diagonal-bit classes per mux column are thus separate from either ripple. The classes k, k p_j and k c_j avoid either ripple by the variable-scope argument in ACTIVE.md. The only remaining comparisons are h z_j and h c_j against preparation. They each depend on z when p,c are held fixed, excluding the p,c ripple. For h z_j take p=c=0 and vary z from zero to 2^j. For h c_j take p=0,c=2^j and vary z from c to c+1. These targets depend on c at fixed a,b as in ACTIVE.md, excluding the preparation of p,z. They are also outside every one-word class.

Let J be the MSB and q=2^J. Every lower-prefix z,c ripple gate ignores that bit of both words, while each target depends on that bit. For j<J, fix c=2^j and toggle z between c and c+q, with p=0. Both targets change. For j=J, h z_J changes when c=0 and z changes from 1 to 1+q. The other target h c_J changes when z=2q−1 and c changes from 0 to q.

For the four final gates use these witnesses, always with admissible p≤z:

- D_J vanishes on equal-MSB pairs. Both targets are one at z=2q−1 and c=q+2^j for j<J, or c=q for j=J. These pairs have equal MSBs and c<z.
- The normalized E_J is one when z=0 and c=q, but both targets are zero.
- V_J vanishes on unequal-MSB pairs. For h z_j take z=2q−1,c=0. For h c_j with j<J take z=2q−1,c=2^j. For h c_J, instead use z=1,c=0. Then V_J is one and h c_J is zero.
- H_J=h is distinct from h z_j by choosing c=0 and a positive z with bit j zero. It is distinct from h c_j by taking c=0,z=1.

All witnesses compare normalized zero-on-zero functions, so they exclude equality up to complement as well. Together with ACTIVE.md, these checks show the only zero-slice merger among the dependent gates is g with h.

## Cost and a zero-slice exchange

Compute the pair comparison using 4w−3 gates by the same ripple. Each noninitial equality gate already supplies the corresponding bit XOR up to sign. Add one XOR for the least significant bit. With exchange bit s, the three gates s∧(a_j xor b_j), a_j xor that mask, and b_j xor that mask implement each pair of swap outputs. Thus p,z take at most 7w−2 gates together. The two later comparisons take at most 8w−6 altogether. There are two gates g,k and four three-gate muxes per bit, giving (7w−2)+(8w−6)+2+12w=27w−6. These are gate upper bounds and therefore also class upper bounds. No equality in the preparation count is needed.

This particular zero family is provably suboptimal. After fixing t=0, replace its MSB mux block by direct formulas `M_J=p_J∧c_J`, `X_J=z_J∨c_J`, and `D_J=p_J∨(z_J∧c_J)`.
These are the three thresholds of the three input MSBs, since p_J and z_J are respectively the AND and OR of the pair's MSBs. The block originally has twelve distinct zero classes, including its eight product terms and inner result I_J. None of those nine non-output classes is used by another bit's mux or by the preparation, and the freshness proof excludes class aliases. Keep all other blocks and give the three MSB outputs their new derivations. This removes nine classes and needs at most one new non-output class, z_J∧c_J, so it saves at least eight. In fact I_J already represents z_J∧c_J on the whole zero slice, which makes retaining it one valid implementation of the replacement. This exchange concerns the explicit construction and does not establish suboptimality of every tight zero family.

## A necessary reuse condition for any optimal zero sorter

Fix a normalized derivation for a minimum-size zero sorter. Trace backwards from the lower output bits, stopping at any of the three MSB output classes. Mark every non-output class reached. An unmarked non-output class has no path to a lower output avoiding those three MSB classes.

There are at most three unmarked non-output classes. Indeed, discard them and rederive all three MSB outputs first, using only raw MSBs A,B,C. The six gates compute P=A∧B, Z=A∨B, P∧C, Z∨C, Z∧C and P∨(Z∧C). Then replay the marked gates and lower outputs in their old relative order. Every required parent is available by the backwards marking rule. The replacement costs at most three non-output classes, so discarding more would contradict minimality. The proof allows the old MSB outputs to feed arbitrarily many later gates.

Thus if a one-loss family had an optimal zero image, at least max(0,w−4) of the w−1 active non-output survivors of L1WIDTH.md would need paths to lower output bits that avoid all MSB output classes. This is a necessary condition only. Paths can be shared, and the count gives no contradiction for families that reuse these gates sufficiently.
