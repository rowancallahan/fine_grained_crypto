# Functional substitution vs constant restriction (script: funcsub.py, raw output: funcsub_out.txt)

Setup: families = all gate wires of an SL circuit; N = #classes (up to complement) not constant/±free var.
Substitution x := H (H = h xor c, h an image wire/free var independent of x); loss = N - N(image), image tables
computed exactly by cofactor-substitution on full truth tables. Modes: const (x:=0/1), reader (h = other input of a gate
reading x directly, c chosen so that gate becomes constant), any (every wire/free var h independent of x, both c).
Masked families: (3,2),(3,3),(4,2) (kadv.py; masked (2,2),(2,3) could NOT be generated: kadv fails for all 150 seeds x nmask 1,2,
only n-1=1 low key => too few low variables). (4,2) added in place of the missing ones. Plain control: lexicographic compare-exchange
network, same NETS, key0 = min, designated key = n-1 (last).

## Per-variable best loss, min/median/max over variables
| family | N | 2w | vars | const | reader | any |
|---|---|---|---|---|---|---|
| masked(3,2) all vars | 327 | 4 | 6 | 8/112/128 | 10/78/93 | 10/84/93 |
| masked(3,2) key2 vars | | | 2 | 8/8.5/9 | 10/11.5/13 | 10/15/20 |
| masked(3,3) all | 695 | 6 | 9 | 2/110/169 | 4/70/101 | 5/70/101 |
| masked(3,3) key2 | | | 3 | 2/3/11 | 4/5/12 | 5/6/20 |
| masked(4,2) all | 759 | 4 | 8 | 2/147/199 | 5/81/118 | 7/87/142 |
| masked(4,2) key3 | | | 2 | 2/4/6 | 5/7/9 | 7/12/17 |
| plain(2,2) all | 11 | 4 | 4 | 5/5.5/6 | 7/7/7 | 7/7/7 |
| plain(2,3) all | 18 | 6 | 6 | 4/5/5 | 7/7/7 | 7/7/7 |
| plain(3,2) all | 33 | 4 | 6 | 5/8.5/12 | 8/10.5/16 | 8/10.5/16 |
| plain(3,3) all | 54 | 6 | 9 | 4/5/10 | 8/8/15 | 8/8/15 |
| plain(3,3) key2 | | | 3 | 4/5/10 | 8/8/12 | 8/8/12 |
| plain(4,2) all | 55 | 4 | 8 | 5/7.5/12 | 7/13.5/20 | 7/13.5/20 |
| plain(4,2) key3 | | | 2 | 5/8.5/12 | 7/13.5/20 | 7/13.5/20 |

(Per-variable raw rows in funcsub_out.txt. Note the masked adversary only resists fixing the designated key; low variables
are cheap to eliminate: loss up to 169 for a single variable.)

## Greedy (max-loss substitution each step, functional or constant) : cumulative loss
| family / scope | cumulative loss after 1,2,3,.. eliminated vars | loss per eliminated var (avg over scope) |
|---|---|---|
| masked(3,2) key2 (reader) | 13, 35 | 17.5 (any: 20, 41 -> 20.5) |
| masked(3,3) key2 (reader) | 12, 17, 21 | 7.0 (any: 20,26,32 -> 10.7) |
| masked(4,2) key3 (reader) | 9, 16 | 8.0 (any: 17,26 -> 13) |
| plain(3,2) key2 | 13, 21 | 10.5 |
| plain(3,3) key2 | 12, 24, 32 | 10.7 |
| plain(4,2) key3 | 20, 26 | 13 |
| plain(2,2) key1 | 7, 11 | 5.5 |
| plain(2,3) key1 | 7, 14, 18 | 6.0 |
| masked(3,2) all | 128,266,311,327 (N exhausted after 4) | 327/4 = 82 per useful step |
| masked(3,3) all | 169,342,504,614,676,695 (exhausted after 6) | 116 |
| masked(4,2) all | 199,362,551,682,735,755,759 (7) | 108 |
| plain(3,2) all | 16,24,30,33 (4) | 8.25 |
| plain(3,3) all | 15,25,34,43,50,54 (6) | 9 |
| plain(4,2) all | 20,35,41,51,55 (5) | 11 |
| plain(2,2) all | 7,11 (2) | 5.5 |
| plain(2,3) all | 7,14,18 (3) | 6 |

(reader and any give identical greedy on "all"; they differ only on key-restricted greedy as shown.)

## Output invariant: (#non-trivial sorter output positions, #distinct classes among them) after k greedy steps
- masked(3,2) key2: (6,6),(6,6),(6,6) -- unchanged after eliminating whole key. masked(3,3) key2: (9,9),(8,8),(8,8),(8,8). masked(4,2) key3: (8,8),(8,8),(8,8).
- plain(3,2) key2: (6,6),(6,5),(5,4). plain(3,3) key2: (9,9),(9,8),(9,7),(8,6). plain(4,2) key3: (8,8),(6,6),(6,6).
- all vars: counts fall to (0,0) after ~V-3..V-4 steps on masked(3,*), (4,2), e.g. masked(3,3): 9,9,8,6,4,4,0; plain(3,3): 9,6,6,5,4,2,0.
  Positions and distinct classes coincide except plain (3,2),(3,3),(4,2) where positions collide (equal up to complement)
  after substitution ((4,2): 4 positions -> 2 classes).
- On the masked adversaries, the sorter outputs stay almost fully non-trivial and distinct after removing the entire designated
  key (6/6, 8/9, 8/8) while the loss is large: the family loss comes from non-output internal classes.

## Verdict
Functional substitution beats 2 classes per eliminated variable on BOTH. Masked: single key variable loss 5-13 (reader), up to 20 (any h)
vs 2 for const-by-design; best key-var constant restriction already 2..9; greedy eliminating the whole designated key loses 21-41 total
(2w = 4/6/4), i.e. 7-20 per variable. Plain control: 7-20 per variable even for the best-var table min (>=7 for reader), greedy per variable 5.5-13.
Reader-based functional gain over constant: masked key vars about +2..+5 (median), any-h up to +3x. The masked adversary is NOT closed
under functional substitution: its 2w bound applies only to constant key fixing.
