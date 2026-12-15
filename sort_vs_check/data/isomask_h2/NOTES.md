# Corrected ThinMaskedOpen3 (every single top fixing kills <= 3): counterexample search (helper H2)

Result: NOT FOUND.

1. Blockzero sorters `layermenu/bzfam/sorter_3_3_{1,2}` (`raise.py`, `raise.out`). Their six single-top-fixing kills are
   (top:=0, top:=1) = (2,9),(2,9),(2,10) and (2,7),(2,8),(2,8). Adding a gate never lowers a kill: a new class adds 1 to N(S)
   and at most 1 to N(S|rho). So no family obtained by adding gates (the only change that keeps S2 = S|top_i:=0 and hence the
   thin instance with conclusion 4) meets "all kills <= 3": kill(top:=1) >= 7 stays. The dual version swaps the roles of 0 and 1.
2. All 364 stored 3-key families and their duals (`scan6.py`, `scan6.out`): 46 have all six kills <= 3. Of these, the only sorters
   are `keyfix/isoadv_3_3_{dce,ordinary}` (all kills = 2, both versions). Their ThinMaskedOpen3 instances (`thinmask.py --nohyp`)
   all have conclusion kill 10. Adding gates leaves S2 unchanged, so raising kill(top_i:=0) to 3 cannot bring the conclusion
   below 10.

Side remark (XOR mask): for g' = t' xor h with h independent of t', `Mask.Thru t' g' f` holds for EVERY f: take
K b w = f(w with t' := b xor h w). So in `MaskedOp XorType`, the Thru clause carries no information.
