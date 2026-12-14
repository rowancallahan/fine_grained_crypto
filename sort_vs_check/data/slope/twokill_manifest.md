# TwoKill <= 7 split search (n=4), L = 11, 12

Build (any 4-core machine): `g++ -O2 -march=native -fopenmp -o twokill_split twokill_split.cpp && g++ -O2 -march=native -fopenmp -o twokill_chunk twokill_chunk.cpp`
(`twokill_common.h` holds shared code; semantics = `kill4set2 L 1 7 2`.)

Split depth D=5 for every L: frontier = 304865 canonical states, 1 s to compute. Checksum (sum of state hashes) fd996328414ef862.
Frontier files are deterministic (sorted); regenerate on each machine or copy: `./twokill_split L 5` -> frontier_L{L}_D5.txt, frontier_L{L}_D5.meta.

## Commands
- L=11: K=64.   for i in 0..63: `./twokill_chunk 11 5 frontier_L11_D5.txt 64 $i`   (measured chunk 0: 154 s on 4 cores; est. 2-5 min each)
- L=12: K=512.  for i in 0..511: `./twokill_chunk 12 5 frontier_L12_D5.txt 512 $i` (measured chunk 7: 420 s on 4 cores, peak ~19M states, a few GB RAM; chunk 0 at K=1024 was 203 s)
- Each chunk writes `chunk_L{L}_{i}_of_{K}.out`; last line is `CHUNK i/K L= D= states= found= COMPLETE` (absent if killed).
- Collect all .out files into one directory, then: `python3 twokill_check.py L D K [dir]`, e.g. `python3 twokill_check.py 11 5 64`, `python3 twokill_check.py 12 5 512`.
  Exit 0 only if every chunk 0..K-1 has a single final COMPLETE line with matching i/K, L, D, frontier count+checksum+cap header, states = |{idx: idx%K==i}|, states sum = 304865. Otherwise exit 1 listing missing/bad chunks. On success it prints the union of FAMILY lines (0 families expected if TwoKill<=7 is impossible).

## Validation (L=10, D=5, K=4)
cap 7: all 4 chunks COMPLETE, states 304865, found=0 (twokill_check OK). cap 8 (`./twokill_split 10 5 8`, `./twokill_chunk 10 5 f 4 i 8`): 1 distinct family (tables 32768 34952 59520 61152 61166 61440 63624 65256 65520 65534), found by chunks 0,1,3.
Note: the cap is an optional last argument (default 7); the checker reads cap from the .meta file.
