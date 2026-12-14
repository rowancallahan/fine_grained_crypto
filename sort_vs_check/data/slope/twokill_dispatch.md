# L=12 dispatch (512 chunks, residue R = i mod 16, 32 chunks per residue)
- R=0..3: tender/k2-tk12-0..3 (running from 23:05)
- R=4..7: tk11 runners k=0..3 after L=11 (branch tender/k2-tk12-(4+k))
- R=8..11: c33run runners k=0..3 after check33 s=17 (branch tender/k2-tk12-(8+k))
- R=12..15: tk12-k runners after their own residue (branch tender/k2-tk12-(12+k))
Sessions tk12-4..7 were created but never started (session limit) and are archived; no new sessions per user.
Final check: collect all chunk_L12_*_of_512.out into one dir; python3 twokill_check.py 12 5 512 <dir>.
