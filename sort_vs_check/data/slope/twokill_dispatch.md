# L=12 dispatch (512 chunks, residue R = i mod 16, 32 chunks per residue)
- R=0..3: tender/k2-tk12-0..3 (running from 23:05)
- R=4..7: tk11 runners after L=11 on their own branches: R=4 tk11-0, R=5 tk11-1, R=6 tk11-2, R=7 tk11-3 (from 23:49–23:55)
- R=8: c33run-0 (switched). R=9: c33run-1 archived 23:32 (dead loop, would not switch); unassigned. R=10: tender k2-check (session ...ZQ3E, branch tender/k2-check) from 23:21. R=11: c33run-3 archived 23:16; reassign to the first runner that frees up.
- R=12..15: tk12-k runners after their own residue (branch tender/k2-tk12-(12+k))
Sessions tk12-4..7 were created but never started (session limit) and are archived; no new sessions per user.
Final check: collect all chunk_L12_*_of_512.out into one dir; python3 twokill_check.py 12 5 512 <dir>.
