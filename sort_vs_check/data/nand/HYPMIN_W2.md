# HYPMIN w = 2 whole-key model (both bits of the removed key := 0)

Scripts: `hypmin/hypmin2.py` (generalised builder: NV variables, bits 0,1 = removed key (x0,x1), others = other keys' bits; key j has
hi bit v(2j+1), lo bit v(2j)), `hypmin/scan.py w2 n hyp Kmax tmo`, `hypmin/w2run.py`; outputs `hypmin/scan_w2_*.txt`, `hypmin/w2_*.txt`.
Required members: outputs of the (n+1)-key 2-bit sorter (hyp: `min` = block 1, `min+2nd` = blocks 1,2, `top` = block n+1, `all`).
Drop = K - #distinct non-atom images under x0=x1=0 (merges counted). The n-key residual outputs are then automatically images.
Pruning as in HYPMIN.md. No witness hypothesis (the required outputs are stronger).

## Results (solver call <= 100-110 s)
| setting | outcome |
|---|---|
| n=1 (2 keys), `all` | feasibility (any family containing the 4 non-atom outputs): UNSAT K<=11, TIMEOUT K=12, SAT K=13,14. Min drop found 10 at K=13 and K=14; "drop <= 9" TIMEOUT (not proved). The known NAND sorter(2,2)=13 matches. 10 >= 9 = 5w-1. |
| n=2 (3 keys), `min`, `top`, `min+2nd` | feasibility UNSAT for K<=10 (`min`), K<=11 (`top`), K<=10 (`min+2nd`); TIMEOUT beyond (K=11..14). No family found, so no drop value. |
| n=2, `all` | not attempted (needs K ~ 25+; SAT cannot reach). |
| n=3 | not feasible. |

Conclusion: the SAT machinery cannot reach the whole-key w=2 model beyond n=1 (64-point tables for n=2, feasibility proofs already
time out at K=11, while the n=2 min block alone needs more gates). The only data point: n=1, full sorter hypothesis, min drop found 10
(>= 9, unproved minimum). No evidence about "min drop >= 9 for n >= 2". Real circuits give >= 20 (coordinator data), per-bit forced 3+3 = 6.
A route that scales would be a per-bit decomposition over the w=1 searches (HYPMIN.md) rather than a joint w=2 SAT.
