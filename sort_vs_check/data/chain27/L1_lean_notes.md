# L1 in Lean (SortVsCheck/AstraL1.lean)

Build: `lake build SortVsCheck.AstraL1`. Axioms of `cols`, `l1_core`, `l1_width_two`: propext, Classical.choice, Quot.sound only. No sorry/native_decide (uses `decide +kernel`, as Cell35Bridge).

## Proved
- `AstraL1.cols`: two-constant-columns lemma. h = psi(x,w), w indep of t, x toggles with t on rows R0,R1, h unchanged-in-t on both with different values => h indep of t.
- `AstraL1.l1_core` (any m, t, any output family o): S SL, N S <= N(S|t:=0)+1, outputs in S, nontrivial, t-dependent, and the ROW CONDITION (for each output o_i: rows R0,R1 with o_i unchanged in t on both, different values, and some output toggles on each row) => two distinct nontrivial t-dependent classes of S that are not output classes.
- `AstraL1.l1_width_two(_le)`: concrete: 7 inputs (a=z0,z1; b=z2,z3; c=z4,z5; t=z6), `sortBit k p` the six outputs, S SL with them as wires, loss <= 1 => the above. Row condition checked by `decide +kernel` with explicit rows (r0, r1).

## Proof structure (Der from exists_der)
1. i1 = first t-dependent class; its gate has a raw literal operand => NonNew at t:=0 (`reader_nonnew`).
2. one loss + `kill_of_nonnew` => no other gate reads the raw literal (`nonnew_unique`, H4).
3. hence if g_i1 does not toggle on a row, nothing toggles (`prop`).
4. i1 is not an output class: g_i1 = psi(t,w), w indep; `cols` with the output's two rows.
5. assuming only i1 is a dependent non-output, the first output class j1 has operands indep or g_i1, so g_j1 = psi(g_i1,w); g_i1 toggles on R0,R1 (step 3), g_j1 unchanged with different values => `cols` => indep, contradiction.

## Astra's argument: checked, no gap found for width >= 2
Steps match. Points she leaves implicit: (a) "no output rereads the control" is exactly step 2 (needs the loss <= 1 hypothesis and Der-nonnew, not just "at most one dependent non-output"); (b) the "two different constant columns" step needs w Boolean (two values cover all rows), which `cols` makes explicit; (c) the case g_j1 = op(g,g) is covered (w constant). The row condition is the precise width hypothesis.

## Remaining
- Width one: the row condition FAILS (on rows with a toggling output, no output bit is unchanged with value 0 for the median word; only value 1). `l1_core` does not apply; the long X/M/D case analysis (AND-type reader g, disabled value g0/g1) is NOT formalised.
- General width w >= 2: not stated for a general `sortBit`, but the same witness rows (a=b>c differing in a second bit) give the row condition; only the finite check generalisation is missing.
- Nothing about the zero-slice collision (the "consequence" part of L1.md).
