# Charging steering after a key restriction

A **paper inequality**, tested below, counts rank-sensitive collisions without double charging the 2nw baseline. The required universal estimate remains open.

At m ≥ 3 keys choose a key and side d (zero or one). Fix that key to d, bit by bit from the top. At each step consider the current classes modulo complement, excluding constants and literals. Write x for the next bit. Group classes by their image modulo complement after x := d. In each nontrivial image retain the first representative. In each trivial image retain a constant or surviving literal representing it, never x. All other original classes are losses, one per class. By KeyZero.step_kill and duality there are at least two losses.

Discard the extreme output bit at this position (minimum if d = 0, maximum otherwise). It becomes constant, and before fixing it is nontrivial since for d = 0 it equals x AND the condition that no other key has a zero prefix through this position. Dualize for d = 1. Orient every remaining lost class to agree with its representative on x = d. Their XOR on x ≠ d is the difference of the two x-derivatives.

Sample each such difference on m rows. For d = 0 the distinguished key has only bit x set, the first r other keys are all zeros and the rest all ones, r from 0 to m−1. For d = 1 complement all bits. These rows realize all possible steering ranks. Let D count distinct nonzero sampled vectors. Then this step loses at least

    2 + max(0, D − 1).

Indeed D distinct signatures require D different lost classes apart from the discarded output. The subtraction reserves the second baseline charge. Matrix rank over GF(2) also works but can be strictly weaker. The signatures themselves need no gates. Across steps the class-count differences telescope. No identification of gates across different restrictions is needed.

Summing over any chain down to two keys, using sortFamBound_two_4w for w ≥ 2, gives

    size ≥ 2nw + sum over deleted keys and bits of max(0, D − 1).

A sufficient open local lemma would give, at every m ≥ 3 and w ≥ ceil(log₂ m), some key and side with sum over its bits at least (5/2) floor(log₂ m) − K for a universal explicit K ≥ 0. This gives c = 5/2 with error at most (K + 15/2)n + 5 by summing the floors and using log₂(n!) ≥ n log₂ n − 2n. No such K is established. A chain-average version would suffice too.

## Exhaustive checks

I used data/keyfix/phi.py wire_tables and sorter_tables to check exact output agreement and computed the above signatures from truth tables, retaining earliest gate representatives in file order. Entries are minima and maxima over all 2m choices of first key and side, summing over the width. Rank uses the same formula with GF(2) rank replacing D.

| data/keyfix file | actual loss above 2w | rank charge | distinct charge |
|---|---:|---:|---:|
| plain_3_2.json | 14–18 | 2–4 | 4–8 |
| plain_3_3.json | 22–30 | 3–6 | 6–12 |
| plain_4_2.json | 14–18 | 2–4 | 4–8 |
| two_3_2_42.json | 0–352 | 0–4 | 0–12 |
| two_3_3_1.json | 0–514 | 0–6 | 0–18 |
| two_4_2_0.json | 0–319 | 0–6 | 0–27 |

All three two-sided examples have zero excess on both sides of the last key. They refute any strictly positive charge required for every designated key at these dimensions. The first-step data do not prove a chain estimate. Next checks would vary the ordering and suffixes on the rank rows and minimize the best-key score adversarially. An independent truth-table replay reproduced every range in the table and all six zero-excess last-key choices. The steering inequality remains a paper argument.
