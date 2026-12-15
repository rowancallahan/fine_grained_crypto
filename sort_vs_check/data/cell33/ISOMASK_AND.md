# Isolated mask, split by the type of the mask gate (Cell33ThinMask.lean)

## Proved: the split
`masked_split`: if `Mask.Masked t c S` then the masking gate `g = op (z t) (h z)` has `op` AND-type
(`((a^α) ∧ (b^β))^γ`, 8 ops) or XOR-type (`xor`, `xnor`). Reason: `g` is non-trivial and depends on `t`;
if `op a b` ignores `b` then `g` is a function of `z t` (trivial); if it ignores `a` then `g` is independent
of `t` (as `h` is). The remaining 10 binary ops depend on both arguments (checked by `decide` over the 16 ops).
`IsolatedMaskAndOpen` / `IsolatedMaskXorOpen` = `ThinMaskedOpen3With` with extra hypothesis
`¬TwoKill t' false S3 ∧ MaskedOp AndType/XorType t' false S3`. `isolatedMaskOpen_of_split` combines them.

## Not proved: the AND-type case
Attempted route (agreement, as in `Theta.not_AO`): with `g' = (t'^a ∧ h^b)^c`, at points with `h^b = 0` the
gate `g'` is constant in `t'`; every non-trivial member of `S3` factors through `g'` (`Thru`), hence is
`t'`-insensitive at those points. Hoped contradiction: some non-trivial sorter output is `t'`-sensitive at a
point with `h^b = 0`.

Why it does not close. After `top_i := 0, t := 0` the tops are `(0, 0, t')`. Writing `K', Ki, Kt` for the
lower parts of the three keys, the lower output bits at `t' = 1` are `(K', max(Ki,Kt), min(Ki,Kt))`, at
`t' = 0` the sorted triple. The non-trivial outputs are `t'`-sensitive exactly on
`U = {K' < max(Ki, Kt)}` (as numbers), and insensitive on the complement. `h` is an arbitrary `t'`-independent
wire, and the choice `h^b = 1` on all of `U` (e.g. `h^b = [K' < max(Ki,Kt)]`, or any wire that is 1 on `U`)
is consistent with every output being a function of `g' = t'`-on-`U`. So no output is sensitive at a point
with `h^b = 0`: the agreement argument yields nothing without knowing `h` is a gate of a specific size/shape.
Ruling this out needs information about how `h` is computed (the family is an arbitrary straight-line family),
i.e. the same structural input as the XOR case; the data never exhibits an isolated instance.
The degenerate `h^b ≡ 1` is excluded by `¬Triv g'`, but `h^b = 1` on `U` is not.
