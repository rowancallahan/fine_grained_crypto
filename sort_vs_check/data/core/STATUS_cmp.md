
## A0 (U2, side model)
- Basis: U2 (no XOR/XNOR), SIDE MODEL; file SortVsCheck/CmpU2.lean. The unconditional bound stays 3w-1 (`U2.checker_size_ge_u2`); 4w-3 NOT proved.
- Proved: `U2.cmpU2LowerOpen_of_step : (forall w >= 2, CmpU2Step w) -> CmpU2LowerOpen` (4w-3 classes, base w=2 from Chk22.five_N) and `U2.checker_size_ge_u2_four_of_open` (CmpU2LowerOpen -> 4w-3 <= C.size for U2 circuits).
- Proved `U2.u2_step_split`: for some c, a_top:=c loses 2 classes, then b_top:=c loses 2 more (total 4), OR the restricted family is `Mono` in b_top, OR its b_top two-kill constant is !c.
- OPEN: `CmpU2Step w` (4 classes lost under a_top:=c, b_top:=c) hence `CmpU2LowerOpen`. Obstruction: optimal circuit loses 3+1 (a_top then b_top), an alternative loses 2+2; one-variable `u2_inv` only gives 2+1.
- Not open: base w=2 (5 gates) holds in U2 via `Chk22.five_N` (SLU.toSL); no B2->U2 conversion needed.
