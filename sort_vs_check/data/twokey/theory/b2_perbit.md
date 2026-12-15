# B2 per-bit semantic kill'_j (fix bits of ONE key k to c, MSB first)

Scripts: `b2pb_lib.py` (S_j = image after fixing first j bits of key k to c; M(S_j) = min SL subfamily containing images of ALL outputs; exact RC2 MaxSAT, sem truth tables), `b2pb_run.py n w [filter] [tmax] [keys]`, `b2pb_anneal.py`, `b2pb_verify.py`, family `b2pb_bucket_5_3.json`.
kill'_j = M(S_{j-1}) - M(S_j); M(S_0) = M of the unrestricted circuit (= N for these, no dead gates, except masked where z-classes are dropped); sum_j kill'_j = M(S_0) - M(S_w) = key-kill' of b2_keykill.md (M_w equals the b2kk residual M). All M exact (data below).
Categories per step (syntactic, S_{j-1} -> S_j): O = output classes becoming constant, Gin = their gate inputs that die, Rd = direct readers of the bit (dying / merged-survivors), merges = sum(fibre-1).

## Data: min over (k,c) of kill'_j, MSB first (j = 1..w); forced categories of the minimising step
| cell | circuit | min kill'_1, _2, _3 | forced at the minimum |
|---|---|---|---|
| (4,2) | machine/Batcher 9cmp | 10, 8 | O=1, Gin=2, readers 3 dead, merges 4 |
| (4,2) | bucket | 12, 4 | O=1, merges 2-6 |
| (4,2) | ripple / insertion | 8,12 / 11,12 | -- |
| (4,3) | machine / Batcher 17cmp | 8, 10, 12 | O=1, Gin=2, RdT 3/3/2, merges 4/4/2 |
| (4,3) | bucket | 28, 12, **4** | j=3: O=1, merges 2, T=2, no reader |
| (5,3) | machine / Batcher | 12, 14, 18 | O=1, Gin 0-2, RdT 2-3 |
| (5,3) | bucket, c=1 | 24, 10, **3** | j=3: O=1, merges 2, T=1, Rd=0, Gin=0 |
| (8,3) | machine / Batcher | 12, 15, 18 | as above |
| (8,3) | bucket, c=1 | 24, 10, **3** | same |
| (5,4),(6,3),(7,3) | bucket c=1 | 52,24,10,**3** / 24,10,**3** | same |
| any n>=4 | any design, LSB-FIRST order | **2**, 4, rest | j=1: T=1 (1 reader dies, 1 reader survives merged), merges 1 |
Other circuits (ripple, insertion, masked: masked = machine exactly, since XOR-chain classes are never needed) have min >= 8 MSB-first. LSB-first: first step kill'_1 = 2 for machine/Batcher/insertion (only c=0 checked in order lsb; c=1 lsb symmetric not run).

## Verdict
Per-bit >= 4 holds at every position for machine/Batcher/ripple/insertion/masked (min 8) and for (4,2),(4,3) bucket (min 4), but FAILS: the bucket sorter (n>=5, w=3,4, c=1, MSB first) has kill'_w = 3 at the LAST bit (exact; Rd=0, Gin=0, only output->const + 2 merges). In c=0 bucket the last step is 4-5. So per-bit 4 per MSB-first step is false in B2; in LSB-first order the first step is 2 for every design. The cumulative claim survives in the data (totals 37 >= 11).
Reproduce: `python3 b2pb_verify.py b2pb_bucket_5_3.json 0 1` -> sorter True, M = [192,168,158,155], kill' = [24,10,3].

## Theory: what one bit needs
Need M(S_j) >= M(S_{j-1}) - 3 for every j, i.e. an UPPER bound on M(S_{j-1}): from a minimum valid subfamily F_j of S_j (outputs of the partial restriction derivable), build a valid subfamily of S_{j-1} of size <= |F_j| + 3. Structure needed: a lift F_j -> classes of S_{j-1} (preimages of image classes, one per class, with inputs lifted consistently) plus at most 3 classes that restore the bit's role (the constant outputs of the top block, the reader of x_{k,j}). The forced-death proof can only give: O (>=1 output class becomes constant) + readers that cannot be lifted; as in b2_keykill.md, L3 (Hall) needs the full key to be fixed, so for a PARTIAL fix only |A|>=1 reader and |O|>=1 are forced, i.e. 2, not 4. The bucket last step realises exactly this (O=1, plus 2 merges, no dead reader: the free bit's reader is already a trivial literal).
## Masking
XOR masking (inputs replaced by prefix-XOR recoveries) is useless against kill': it only ADDS classes to S, can only lower M(S_j) (more derivations) and never lowers M(S_{j-1}) below the unmasked circuit; data: masked = machine exactly. Annealer (`b2pb_anneal.py`: function-preserving re-derivation of gates from other wire pairs + XOR helper insertion, objective min_j kill'_j, k=0, 100 s each on (4,2),(4,3) from machine/bucket) found no improvement (8 / 8 / 4 / 4 = start). No masking construction beats the bucket counterexample; the refuting family is the (5,3) bucket sorter (192 gates, JSON above), c=1, key 0, j=3, kill'=3.
