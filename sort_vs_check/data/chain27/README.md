# Chain27Four: 4-input 3-output function, class count N

Spec as relayed (Astra's exact spec not yet published): inputs (t,a,b,c); t=0 -> sorted lows
(min, med, max) = (a&b&c, MAJ, a|b|c); t=1 -> AND and OR of the two other lows, then the singled low.
Variants (a = singled low; by symmetry of the t=0 part the choice of singled low is immaterial):
- V1: t=1 -> (b&c, b|c, a)   [aligned with (min, med, max)]
- V2: t=1 -> (a, b&c, b|c)   equivalent to V1 (complement a,b,c, reverse outputs; N is up to complement)
- V3: t=1 -> (b&c, a, b|c)

Measure: N S of Threshold.lean (SL families, classes mod complement, constants/literals excluded).
min N = min number of B2 gates when outputs are needed only up to complement and literals are free
(one gate per class; extra/duplicate/trivial members only add). SAT counts gates (chain_sat.py).

| variant | G=5 | 6 | 7 | 8 |
|---|---|---|---|---|
| V1 | UNSAT | UNSAT | UNSAT 1.5s | SAT |
| V3 | UNSAT | UNSAT | UNSAT 2.2s | SAT |

So min N = 8 for both: Astra's claim (UNSAT 7 / SAT 8) reproduced. Symmetry breaking used (WLOG):
normal gates (f(0,0)=0; outputs are up to complement), gates depend on both inputs, every gate read
or an output, canonical order. Solution for V1 at 8: v1_8_solution.txt (inputs 0..3 = t,a,b,c).
