# check(3,3) statuses
Each run capped at 30 min (timeout 1800), empty output = killed by cap = TIMEOUT (not UNSAT):
- sat.py check 3 3 17 (cadical153, extra=2): TIMEOUT
- sat.py check 3 3 18: TIMEOUT
- cegar.py 16: TIMEOUT
- cegar.py 17: TIMEOUT
No circuit <= 17 found. Hand constructions: none verified (w=2 trick generalised to the low bit gives H_i+t_i<=H_{i+1} on 2-bit H, same problem).
