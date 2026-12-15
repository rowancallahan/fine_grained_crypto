# TWOSIDED: one family capping ONE designated key at 2w under BOTH k:=0^w and k:=1^w

Script: `twosided.py n w seed0 seed1 [secs]` (copy of kadv.py; `Fam2` tracks two restrictions of the designated key
n-1: x:=0^w = low block, x:=1^w = top block; a gate is "lost" if its class is trivial/duplicate under EITHER restriction;
outputs: min key via `unmask_top`, MAX key via `unmask_top` on the complemented mask with a complemented final gate (op (i,j,1)),
middle keys `reveal`; reserved restricted output classes are protected for both sides; constant-1 wire emitted if needed).
Checked with `verify_sl.py` (SL valid, sorter exact). Files: two_3_2_42.json, two_3_3_1.json, two_4_2_0.json.

## Results (designated key = key n-1; losses by kf.py and verify_sl.py agree)
| (n,w) | builds | loss(k:=0^w) | loss(k:=1^w) | best max | 2w | 4w-2 |
|---|---|---|---|---|---|---|
| (3,2) | 21/156 seeds (30 s-2 min runs) | 4 | 4 | 4 | 4 | 6 |
| (3,3) | ~500 built of ~570 tried (2 x ~280 s) | 6 | 6 | 6 (227+247 seeds exactly 6/6; others 7-8) | 6 | 10 |
| (4,2) | ~800 built of ~850 | 4 | 4 | 4 (770 seeds exactly 4/4) | 4 | 6 |
| (2,3) | 0/3000 | - | - | - | 6 | 10 |
Other keys of the same families lose 240-500 (of N~300-800): only the designated key is protected (as in kadv).

## Verdict
YES for n>=3: a single family caps the designated key at exactly 2w under both fixings simultaneously (the 13-41 on the 1^w
side of kadv was just the unprotected max side). Nothing in the masked arithmetic is asymmetric: x_j^mask restricts to
mask or ~mask (same class), min outputs are the only 0-side constants (handled by unmask_top, T(x=0)=0), max outputs the only
1-side constants (handled by the dual: unmask ~T, T(x=1)=1, final gate with output negation). The non-output chain
links (x_j^y-mask, w per side) are the other w.
(So a key-axis argument cannot rely on "fixing one key to a worst side forces > 2w for that key": the designated key's loss is 2w
for both sides; any lower bound must come from the OTHER keys / choosing the key adaptively.)

## (2,3): obstruction (not a collision of true values)
All builds fail with `mand failed`: y-space has only 3 variables (2^8 points), the mask pool for masked AND is exhausted
(restricted classes are shared across both sides; with n=2 every non-output class must also survive for the other key, cf.
ALLFIX lemn2: loss >= 2w+1 for n=2 anyway). So n=2 cannot reach 2w for tiny w; this is the small-space effect, not a two-sided one.
No forced collision between the 0-side constants (min bits, comparison bits g=[k>b]) and the 1-side constants (max bits,
g'=[k<b]) was found: they are different true values, masked by independent y-masks and unmasked by different gates.
