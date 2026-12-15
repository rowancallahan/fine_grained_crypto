# Cell35Bridge notes

File: `SortVsCheck/Cell35Bridge.lean` (build: `lake build SortVsCheck.Cell35Bridge`; axioms: propext, Classical.choice, Quot.sound only).

Five-input order `(y,B,a,b,c) = (z0..z4)`, matching `data/chain27/five_sat.py` F (cross-checked in Python: the Lean
`fiveQ, fiveR, fiveLow0..2` equal F's outputs on all 32 inputs; in Lean they are checked against the true sorter
outputs by `sorted7_iota`, `decide +kernel`).  Seven-input order adds `A = z5`, `C = z6`; keys `(0,A,a),(0,B,b),(y,C,c)`.

Defined: `Five13 : Prop`.  Proved: `two_kill` (generic: a class that becomes constant under `t:=c` plus a different class
depending on `t` give 2 kills; uses `Theta.Der`/`kill_of_nonnew`), `seven_bound : Five13 -> SL T -> wires -> 16 <= N T`
(kills: A:=0 loses 2 via `two_kill` with the high minimum and the high median; C:=0 then loses 1 via `Mask.drop_one`
with the high maximum), `residual16_of_five13` (absolute: 16 <= N (twoTopZeroW S i j) for all i != j),
`sortFamBound_three_three_22_of_five13`, `sortFamBound_three_five_36_of_five13`, `strictSeparation_three_five_of_five13`.

`MuxResidualLower 1 2` itself is NOT derived: it quantifies over arbitrary B with `SortFamBound 3 2 B`, and an absolute bound 16
beats `B+2` only if `B <= 14`.  Only `muxResidualLower_one_two_of_five13_le (H) (hB : forall B, SortFamBound 3 2 B -> B <= 14)`
is proved (needs an upper-bound sorter family, unavailable).  The width step instead uses `widthStep_of_residual_abs`
(copy of `widthStep_of_muxResidual` with the bound for the fixed B = 14).

Paper argument: no gap found.  Refinement of the written proof: the 2 kills from A:=0 do not need "first reader" analysis;
the high minimum `A&B&(y|C)` becomes constant, and the earliest A-dependent class other than it (exists: the high median
is A-dependent and a different class) has a parent that is the literal A or the minimum class, both constant under A:=0,
so it is non-new.  The third kill is `drop_one` on C using the high maximum `C | (!y & B)` after A:=0.
