# Task 1 — Size constraints on a first failure

A first failure of the linear bound must miss it by exactly one class. This fixes the size of both the original family and every seven-class peel, and caps the loss for every order-preserving embedding of shorter keys that can be implemented for free. The exact-size reduction is formalized in `SortVsCheck/Cell33Exact.lean`. The remaining exclusion is open.

## Equivalence

Use actual width `W = w + 2`. The following two propositions imply one another.

1. `IsolatedMaskSmall`.
2. For all `W ≥ 2`, `SortFamBound 3 W (8 * W - 4)`.

For 1 ⇒ 2 apply `thinMaskedOpen3P_of_cases` (Cell33ThinMaskS.lean), then `row3_of_small` (Cell33ThinFix.lean). For 2 ⇒ 1, instantiate the family bound with `S F hF hS hW` (KeyZero.lean, definition of `SortFamBound`). This contradicts the strict upper bound in `SmallP` before using the isolated mask. The same equivalence holds for `ThinMaskedSmall`.

## Tightness at the first failing width

Choose the least W violating 2. Width two has bound 13 by applying `widthStep_three_seven` to `SortFamBound 3 1 6` from `sortFamBound_general`. Width three has bound 20 by `sortFamBound_three_three` (Cell33Theta.lean). Thus W ≥ 4. At W − 1 the linear bound holds. Apply `widthStep_three_seven` to that bound to get

    8(W − 1) − 4 + 7 = 8W − 5 ≤ N S < 8W − 4.

Consequently every offending S at this W satisfies all of the following.

* N S = 8W − 5. A smaller sorter family at W is impossible.
* No `Peel 3 (W − 2) 8 S` exists. Every witness for a seven-class peel has exactly 8(W − 1) − 4 classes and is optimal. Such a witness exists by `peel_seven_of_theta cell33Theta` (Cell33L7.lean).
* The maximum single top loss is exactly three. At least four contradicts `claimB8_kill`. At most two contradicts `peel_eight_of_L8 l8Theta`. Duality permits orienting a maximum to zero. The all-zero top loss is then exactly seven by the four additional classes from `claimB_zero_k` and the upper bound via `peel_of_zero`. The all-one top loss is at most seven by duality.
* When W = 4 the size is 27 and a seven-class peel leaves 20. In this case every further seven-class peel must hit 13, then 6. At each of widths 3 and 2 no eight-class peel exists by the same arithmetic. In particular M must be three at both subsequent stages as well.

These optimality statements use least width. They need not apply to an arbitrary family supplied by `SmallP`.

## Additional restrictions to test

Delete any one column by embedding W − 1 bit inputs into W bits, sorting, then projecting away that output column. The embedding may insert a common constant, a common literal of any input (possibly complemented), or a duplicate of the preceding bit in each key. A common inserted bit is equal across the three keys on every instance, preserving comparisons. For the duplicate, two keys that differ earlier retain their order, and keys that tie through the preceding bit have equal inserted bits. For the final column, even three independently chosen literals work because differences there can only break ties among equal shorter keys.

For constants and uncomplemented projections, each embedding maps atoms to atoms, so `sl_cmp` and `isWire_cmp` apply directly. For a complemented projection, first add a NOT gate on the relevant shorter input to the restricted family. Its function is trivial for `N`, so this costs zero classes. Replay each original gate in order using these wires, the remaining atoms, or earlier restricted gates. The extra NOT gates ensure every projected output is a wire even if it becomes a complemented projection. This argument is about family classes, not a zero-cost NOT gate in the circuit model.

Each resulting family has at least 8(W − 1) − 4 classes. Hence any one such embedding that drops eight classes excludes the candidate. If it drops seven, deleting even one more class while retaining straight-line closure and all projected outputs also excludes it.

The common-bit argument extends to any Boolean wire already computed before the first use of that column, provided the wire is independent of the deleted inputs and available in the restricted family before use. To justify this extension one must replay the straight-line order with wire substitution, since `sl_cmp` alone only handles atoms. The literal cases above need no such extension.

## Remaining gap

No argument here forces the eighth loss or an extra removable class. A test at width four can reject a candidate as soon as one of the embeddings above loses eight, or a seven-loss embedding yields a residual with M other than three. At W ≥ 5, a seven-loss residual has size 8(W − 1) − 4, and the lower bound at W − 2 permits an eight-class peel from that residual. A fixing that loses at least five would yield a peel of at least nine by `claimB_kill_k`, so its maximum single top loss is at most four.
