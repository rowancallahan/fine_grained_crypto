# check(3,3) statuses
Each run capped at 30 min (timeout 1800), empty output = killed by cap = TIMEOUT (not UNSAT):
- sat.py check 3 3 17 (cadical153, extra=2): TIMEOUT
- sat.py check 3 3 18: TIMEOUT
- cegar.py 16: TIMEOUT
- cegar.py 17: TIMEOUT
No circuit <= 17 found. Hand constructions: none verified (w=2 trick generalised to the low bit gives H_i+t_i<=H_{i+1} on 2-bit H, same problem).

s=18 cube 0 (cegar_cube.py 18 0, 25-min cap): TIMEOUT. s=17 cubes (lead's runners, first 4 cubes): TIMEOUT at 25 min, stopped.
Tried by reasoning only (no brute-force-verified circuit <=19 beyond the generic one): w=2 trick on the low bits (borrow t_i = l_i&~l_{i+1} for 1 low bit; adjacent t's exclusive but the high part is 2-bit so H_i+t_i<=H_{i+1} is a full 2-bit comparison again); 2-bit-low borrow B_i can be 1 for both neighbours so the sequence trick fails. No construction reached 18 or 17.
Not done: Lean file Check33.lean / strictSeparation_three_three (no circuit exists to formalise).
