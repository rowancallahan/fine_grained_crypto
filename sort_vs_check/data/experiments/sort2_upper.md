# Upper bounds for sort(2,w) (B2 circuits, exact min/max outputs)

Scripts: `synth.py` (exact SAT synthesis with don't-cares, optional "output h independent of input p"), `step.py` (MSB-first state-machine step search, log `step_out.txt`), `lsb.py`/`lsb2.py` (LSB-first block search), `step3.py` (3-bit state try), `construct_sort2.py` (builds + exhaustively verifies; `python3 construct_sort2.py lsb|msb W`), `s3.py` (direct sort(2,3) SAT). Circuits as gate lists in `sort2_lsb.json`, `sort2_msb.json` (gate = [j,k,tt], tt indexed 2*x_j+x_k; wires 0..w-1 = a MSB-first, w..2w-1 = b; gate t is wire 2w+t; outputs = min bits MSB-first then max bits). All verified on all 4^w inputs (LSB-first w=2..8, MSB-first w=2..6).

## Results
| w | best upper bound | construction |
|---|---|---|
| 1 | 2 (optimal) | AND/OR |
| 2 | 9 (optimal) | MSB-first (reproduces optimum) |
| 3 | 17 | MSB-first (8w-7); LSB-first gives 18 |
| 4 | 25 | tie (8w-7 = 7w-3) |
| 5 | 32 | LSB-first |
| 6 | 39 | LSB-first |
| 7 | 46 | LSB-first |
| 8 | 53 | LSB-first |

Formula: sort(2,w) <= min(8w-7, 7w-3); slope 8 (MSB-first) or 7 (LSB-first) gates per bit. So sort(2,3) in [11,17].

## Constructions
MSB-first: state in 2 wires encoding {equal, a<b, a>b}; step blocks found by exact SAT over all 24 code assignments: first bit 4 gates (state out only), middle bit 8 (proved minimal for 2-bit state: 7 UNSAT), last bit 5 (no state out). Total 4+8(w-2)+5 = 8w-7. A 3-bit state (one-hot and two others) does not give a 7-gate middle step (6,7 UNSAT).

LSB-first: c_j = [a-suffix > b-suffix] (1 wire), s = c at the top bit = [a>b]. Block (c,a,b,s) -> (c', min_j, max_j) with min_j = s?b_j:a_j, c' independent of s (needed, else cyclic): exact minimum 7 gates (4,5,6 UNSAT). Low-end block (a,b,s)->(c',min,max): 5. Top block (c,a,b)->(s,min,max): 6 (3,4,5 UNSAT). Total 5+7(w-2)+6 = 7w-3. (Per bit min_j xor max_j = d_j is shared inside the blocks.)

Example (LSB-first, w=2, 11 gates) and (MSB-first, w=3, 17 gates) are in the json files; w=3 LSB-first (18) is in sort2_lsb.json.

## SAT, sort(2,3) direct (satenum encoding, extra=2, cadical153, 120 s cap, 4 parallel on 4 cores)
| size | result |
|---|---|
| 17 | unknown (known SAT by construction; solver does not find it in 110 s) |
| 16, 15, 14, 13, 12 | unknown (timeout) |
So direct SAT is too weak at this size; no improvement over 17. Block-level SAT (2-bit chunk block c,a1,b1,a0,b0,s with 14/13/12 gates; 2-bit top block <=12; 2-bit low block <=11/10) also timed out (unknown, 100-900 s), so a 6.5-slope chunked construction is untested. sort(2,4) SAT not attempted.
