# check(3,3) cube manifest

Cubes: gate 0 (the first gate; it reads two inputs) fixed to (input pair, op). 36 pairs x 5 normal-form ops = 180 chunks per size s (exhaustive partition).
Chunk c: pair = c//5 (colex order of pairs of 9 inputs), op = c%5. Encoding: CEGAR version of ../search/sat.py (same normal form + symmetry breaking).

Setup: `pip install python-sat`; `cd sort_vs_check/data/check33; mkdir -p results`

Per chunk (s in {16,17,18}, c in 0..179), e.g.:
    python3 cegar_cube.py 17 42 > results/17_42.out 2>&1
Loop for a size:  `for c in $(seq 0 179); do python3 cegar_cube.py 17 $c > results/17_$c.out 2>&1; done`  (parallelise by splitting the c range)
Prints `DONE s c UNSAT` or `DONE s c SAT` (SAT also prints the circuit line) as the last line.

Check: `python3 check_chunks.py 17` -- asserts all 180 logs exist, have one DONE line, prints `size 17: 180/180 UNSAT REFUTED` only if all UNSAT. Any missing/incomplete chunk raises AssertionError.
A size is refuted only if all 180 chunks are UNSAT. Commit the results/ logs on branch tender/k2-check33.
Note: per-chunk runtime is unmeasured (chunk 0 at s=17 had not finished after 2 min).
