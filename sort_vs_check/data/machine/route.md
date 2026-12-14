# ROUTE(n,t,p): routing n records (t-bit tag, p-bit payload) by tag

Spec (matches `SortVsCheck/Routing.lean`, `Routes`): on inputs whose n tags are pairwise distinct,
output the records in increasing tag order; all other inputs are don't-cares. Layout: record i =
key i of w = t+p bits, tag = top t bits. Basis B2, gates counted, constants/complements of
outputs are not free (an output must be an input or a gate).
Two variants: **pay** (only the n*p payload output bits) and **full** (tag bits too; on distinct
tags the sorted tags are a function of the tag set, a constant when n = 2^t).

Tool: `route.py` (exact SAT synthesis `exact.synth`, patched copy that forbids one gate serving two
outputs whose targets are complements; the stock `_synth` asserts in that case, which is what
happens for constant tag outputs 0 and 1). Cap 120 s per SAT call, one job at a time (memory).
Calls whose estimated clause count exceeds 1.2e7 are not run (`SKIPPED_MEM`), so no number below
comes from an out-of-memory crash. Raw data: `route_results.jsonl`, `route_slice_results.jsonl`.

Upper bound U: comparator network on tags (n=2: 1 comparator, n=3: 3, n=4: 5), swap bit
s = [tag_a > tag_b] (free when t = 1, else (t-1)*4 gates since tags are distinct and the last bit
decides), then a conditional swap of every bit pair, **c = 4 gates per pair** (d = a^b, e = d&s,
a^e, b^e; the "3" in the task text is the d,e,a^e count, the b^e output costs a fourth gate and no
sharing was found: n = 2 slice is exactly 4). Hash-consed, dead gates pruned, verified on all rows.

## Table (L = smallest size not refuted, i.e. all sizes < L are UNSAT; best = smallest size found)

| n | t | p | inputs | variant | rows | L (lower) | U = best known | exact? | checker (n-1)(4w-3)+(n-2), w=t+p |
|---|---|---|-------|---------|------|-----------|----------------|--------|----------------|
| 2 | 1 | 1 | 4  | pay  | 8     | 4  | 4  | yes | 5 |
| 2 | 1 | 1 | 4  | full | 8     | 6  | 6  | yes | 5 |
| 2 | 1 | 2 | 6  | pay  | 32    | 8  | 8  | yes | 9 |
| 2 | 1 | 2 | 6  | full | 32    | 10 | 10 | yes | 9 |
| 2 | 1 | 3 | 8  | pay  | 128   | 10 | 12 | no (10 and 11 TIMEOUT at 120 s) | 13 |
| 2 | 1 | 3 | 8  | full | 128   | 11 | 14 | no (11 TIMEOUT, 13 TIMEOUT) | 13 |
| 3 | 2 | 1 | 9  | pay  | 192   | 9  | 33 | no (9 TIMEOUT; 32 too big to run) | 19 |
| 3 | 2 | 1 | 9  | full | 192   | 11 | 45 | no | 19 |
| 3 | 2 | 2 | 12 | pay  | 1536  | 9  | 45 | no | 27 |
| 3 | 2 | 2 | 12 | full | 1536  | 10 | 57 | no | 27 |
| 3 | 2 | 3 | 15 | pay  | 12288 | 2  | 57 | no (even s=2 too big for the memory guard) | 35 |
| 3 | 2 | 3 | 15 | full | 12288 | 2  | 69 | no | 35 |
| 4 | 2 | 1 | 12 | pay  | 384   | 9  | 60 | no | 29 |
| 4 | 2 | 1 | 12 | full | 384   | 10 | 62 | no | 29 |
| 4 | 2 | 2 | 16 | pay  | 6144  | 3  | 80 | no | 41 |
| 4 | 2 | 2 | 16 | full | 6144  | 3  | 82 | no | 41 |

(n=4, p=3 has 20 inputs and is skipped.) Where the table says `exact`, every size below L is UNSAT
and the circuit of size L was verified on all rows. For n >= 3 the lower bounds are essentially
trivial (exact SAT does not get past ~9 gates at these row counts) and the upper bounds are the
network construction, so the table says nothing exact about n >= 3.

Exact n = 2 results: ROUTE_pay(2,1,p) = 4p for p = 1,2 (p = 3: 10..12), i.e. 4 gates per payload
bit and **no tag cost at all** (t = 1: the control wire is the first tag bit). ROUTE_full =
ROUTE_pay + 2 for p = 1,2: the two output tag bits are the constants 0 and 1, each a gate.
Compared with the checker, 4w-3 = 4p+1: the router (payload only) is **one gate cheaper than the
checker** at n = 2, the full router (with the two constant tag outputs) is one gate dearer.
For n >= 3 the construction (33, 45, 57 for n=3,p=1..3; 60, 80 for n=4) is above the checker
(19, 27, 35; 29, 41), but its lower bound is far from this, so no comparison is established.

## Per-payload-bit cost (slope in p)

Constructed: n=2: 4; n=3: 12 (33→45→57); n=4: 20 (60→80). These equal c*(#comparators) = 4 * 1,3,5,
and c*ceil(log2 n!) = 4*1, 4*3, 4*5 (log2 2! = 1, log2 6 = 2.58, log2 24 = 4.58). The coincidence
for n = 3,4 is exactly the sorting-network size equalling ceil(log2 n!) (known to be optimal for
n <= 4). So the construction does match `c * ceil(log2 n!)` at these sizes; whether a circuit does
better is exactly what exact synthesis could not decide for n >= 3.

Bit-slice relaxation (`route_slice.py`): give the circuit the sorting permutation as k free
control wires (a code, other codes don't-care) plus n payload bits, and ask for the min gates to
route the n bits (control cost excluded; this is the per-payload-bit cost if control wires are
computed once and shared):

| n | control code | k | result |
|---|--------------|---|--------|
| 2 | binary | 1 | exactly 4 (1-3 UNSAT, 4 SAT) |
| 3 | binary index of the permutation | 3 | >= 9 (1..8 UNSAT, 9 TIMEOUT), <= 12 |
| 3 | comparator-network swap bits | 3 | >= 9 (1..8 UNSAT, 9 TIMEOUT), 11 TIMEOUT, <= 12 |
| 3 | gray code of the index | 3 | >= 9 (1..8 UNSAT, 9 TIMEOUT), <= 12 |
| 4 | comparator-network swap bits | 5 | >= 9 (1..8 UNSAT, 9 TIMEOUT), <= 20 |

(Upper bounds from the swap network, not re-found by SAT.) This is a model of "shared control",
not a lower bound on ROUTE itself (a circuit may route without shared control wires).

## Answer

Does the per-payload-bit cost grow like log2(n!) at these sizes, or do circuits find cheaper
routing? **Undecided beyond n = 2.** What is established: for n = 2 the cost is exactly 4 gates
per payload bit and nothing is saved by sharing (p = 1,2 exact; p = 3 bracket 10..12 consistent).
The comparator-network construction has slope 4, 12, 20 for n = 2, 3, 4, which is c*ceil(log2 n!)
exactly, and no SAT run found anything cheaper, but the SAT lower bounds for n >= 3 (about 9
gates) are far below the constructions (12 and 20 per bit for the slice relaxation; 33+ for whole
cells), so cheaper routing is neither found nor excluded. Per payload bit: the checker costs (n-1)*4 per extra key bit (4, 8, 12 for n = 2, 3, 4); the
constructed router costs 4, 12, 20, i.e. 1x, 1.5x, 1.67x the checker slope. This ratio is a
property of the construction only; no exact data confirms it for n >= 3.
