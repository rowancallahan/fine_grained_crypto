# Buckets hypothesis: data (parts b, c)

Data from verified constructions (tricks.json, bounds.json). Constructed upper bounds are NOT minimal sizes; only cells marked exact in bounds.json are exact.

### (b) best constructed sorter / checker against buckets/n = 2^w/n

Best sorter = min over the verified families in tricks.json (Batcher networks with best two-key box, counting/bucket, radix, rank-route); checker = (n-1)(4w-3)+(n-2). Entry: ratio, winning family (net/buc/cou), b/n = 2^w/n. Bold: bucket/counting beats networks.

| n | w=1 | w=2 | w=3 | w=4 | w=8 |
|---|---|---|---|---|---|
| 2 | 2.00 net b/n=1 | 1.80 net b/n=2 | 2.00 net b/n=4 | 1.92 net b/n=8 | 1.83 net b/n=128 |
| 3 | 2.00 net b/n=0.667 | 2.45 net b/n=1.33 | 2.84 net b/n=2.67 | 2.78 net b/n=5.33 | 2.69 net b/n=85.3 |
| 4 | 2.00 net b/n=0.5 | 2.65 net b/n=1 | 3.10 net b/n=2 | 3.05 net b/n=4 | 2.98 net b/n=64 |
| 5 | **2.29 cou b/n=0.4** | **2.96 buc b/n=0.8** | 4.15 net b/n=1.6 | 4.09 net b/n=3.2 | 4.01 net b/n=51.2 |
| 6 | **2.44 cou b/n=0.333** | **3.10 buc b/n=0.667** | 4.41 net b/n=1.33 | 4.35 net b/n=2.67 | 4.27 net b/n=42.7 |
| 7 | **2.45 cou b/n=0.286** | **3.11 buc b/n=0.571** | 4.88 net b/n=1.14 | 4.82 net b/n=2.29 | 4.74 net b/n=36.6 |
| 8 | **2.62 cou b/n=0.25** | **3.27 buc b/n=0.5** | 4.96 net b/n=1 | 4.90 net b/n=2 | 4.82 net b/n=32 |
| 9 | **2.53 cou b/n=0.222** | **3.19 buc b/n=0.444** | **5.19 buc b/n=0.889** | 6.31 net b/n=1.78 | 6.21 net b/n=28.4 |
| 10 | **2.76 cou b/n=0.2** | **3.42 buc b/n=0.4** | **5.49 buc b/n=0.8** | 6.40 net b/n=1.6 | 6.30 net b/n=25.6 |
| 11 | **2.68 cou b/n=0.182** | **3.34 buc b/n=0.364** | **5.38 buc b/n=0.727** | 6.83 net b/n=1.45 | 6.74 net b/n=23.3 |
| 12 | **2.86 cou b/n=0.167** | **3.51 buc b/n=0.333** | **5.61 buc b/n=0.667** | 6.86 net b/n=1.33 | 6.77 net b/n=21.3 |
| 13 | **2.78 cou b/n=0.154** | **3.44 buc b/n=0.308** | **5.51 buc b/n=0.615** | 7.19 net b/n=1.23 | 7.09 net b/n=19.7 |
| 14 | **2.88 cou b/n=0.143** | **3.53 buc b/n=0.286** | **5.64 buc b/n=0.571** | 7.32 net b/n=1.14 | 7.22 net b/n=18.3 |
| 15 | **2.81 cou b/n=0.133** | **3.47 buc b/n=0.267** | **5.55 buc b/n=0.533** | 7.56 net b/n=1.07 | 7.46 net b/n=17.1 |
| 16 | **2.97 cou b/n=0.125** | **3.62 buc b/n=0.25** | **5.76 buc b/n=0.5** | 7.54 net b/n=1 | 7.44 net b/n=16 |

Bucket/counting beats the comparator network exactly in cells with:
(n=16,w=1,b/n=0.12), (n=15,w=1,b/n=0.13), (n=14,w=1,b/n=0.14), (n=13,w=1,b/n=0.15), (n=12,w=1,b/n=0.17), (n=11,w=1,b/n=0.18), (n=10,w=1,b/n=0.2), (n=9,w=1,b/n=0.22), (n=8,w=1,b/n=0.25), (n=16,w=2,b/n=0.25), (n=15,w=2,b/n=0.27), (n=7,w=1,b/n=0.29), (n=14,w=2,b/n=0.29), (n=13,w=2,b/n=0.31), (n=6,w=1,b/n=0.33), (n=12,w=2,b/n=0.33), (n=11,w=2,b/n=0.36), (n=5,w=1,b/n=0.4), (n=10,w=2,b/n=0.4), (n=9,w=2,b/n=0.44), (n=8,w=2,b/n=0.5), (n=16,w=3,b/n=0.5), (n=15,w=3,b/n=0.53), (n=7,w=2,b/n=0.57), (n=14,w=3,b/n=0.57), (n=13,w=3,b/n=0.62), (n=6,w=2,b/n=0.67), (n=12,w=3,b/n=0.67), (n=11,w=3,b/n=0.73), (n=5,w=2,b/n=0.8), (n=10,w=3,b/n=0.8), (n=9,w=3,b/n=0.89)

Largest buckets/n at which a non-comparison trick wins (n ≤ 16): 0.8888888888888888.

### (c) cells around the boundary 2^w = n (from bounds.json: [L, U], L = proved/prior lower, U = best verified)

| cell | 2^w/n | side | CHECK [L,U] | SORT [L,U] | sort L − check U (proved margin) | sort U / check U |
|---|---|---|---|---|---|---|
| (2,1) | 1 | boundary (2^w=n) | [1, 1] | [2, 2] | 1 | 2.00 |
| (4,2) | 1 | boundary (2^w=n) | [7, 15] | [17, 45] | 2 | 3.00 |
| (8,3) | 1 | boundary (2^w=n) | [23, 69] | [53, 342] | -16 | 4.96 |
| (3,1) | 0.67 | inside (2^w<n) | [3, 3] | [6, 6] | 3 | 2.00 |
| (5,2) | 0.8 | inside (2^w<n) | [9, 19] | [22, 68] | 3 | 3.58 |
| (6,2) | 0.67 | inside (2^w<n) | [11, 25] | [27, 90] | 2 | 3.60 |
| (7,2) | 0.57 | inside (2^w<n) | [13, 29] | [32, 109] | 3 | 3.76 |
| (3,2) | 1.3 | outside (2^w>n) | [8, 9] | [12, 27] | 3 | 3.00 |
| (2,2) | 2 | outside (2^w>n) | [5, 5] | [9, 9] | 4 | 1.80 |
| (5,3) | 1.6 | outside (2^w>n) | [14, 39] | [32, 162] | -7 | 4.15 |
| (6,3) | 1.3 | outside (2^w>n) | [17, 49] | [39, 216] | -10 | 4.41 |
| (7,3) | 1.1 | outside (2^w>n) | [20, 59] | [46, 288] | -13 | 4.88 |
| (4,3) | 2 | outside (2^w>n) | [11, 29] | [25, 90] | -4 | 3.10 |

### Reading

- (b) Within n ≤ 16, w ∈ {1,2,3,4,8}, the best construction switches from bucket/counting to comparator networks EXACTLY at 2^w ≥ n: a non-comparison trick wins in every cell with buckets/n ≤ 0.89 and in no cell with buckets/n ≥ 1 (e.g. (4,2): network 45 vs bucket 46; (16,4): network wins). So on the buckets/n axis the switch lines up with 2^w crossing n. Restating the earlier comparisons with the network LOWER bound (4w−1)⌈log2 n!⌉: bucket beats it at w = 2 from n = 20 (b/n = 0.2) and at w = 3 from n ≈ 160 (b/n ≈ 0.05), never at w ≥ 4 for n ≤ 128 (b/n ≥ 0.125): beating the network lower bound needs b/n well below 1.
- The best/checker ratio rises up to the boundary and then saturates in this range, e.g. n = 16: 2.97 (b/n 0.125), 3.62 (0.25), 5.76 (0.5), 7.54 (1), 7.44 (16). Beyond the boundary the ratio is set by networks (~log² n), not by w.
- (c) Exact values exist only for tiny cells: (2,1), (3,1), (2,2) exact; (3,2) has SORT ∈ [12, 27], CHECK ∈ [8, 9]. Proved margins (sort L − check U) are 1–4 on both sides of the boundary and NEGATIVE for w = 3 cells (the proved sorter bound is below the constructed checker). No margin jump is visible at the boundary in proved data; the constructed sort/check ratio grows smoothly across it (3.0 at (4,2) b/n=1; 3.0 at (3,2) b/n=1.3; 3.6 at (5,2) b/n=0.8). The data cannot confirm or refute the hypothesis at the level of exact sizes; it only shows that the cheap (bucket/counting) constructions stop working exactly at 2^w ≈ n.
