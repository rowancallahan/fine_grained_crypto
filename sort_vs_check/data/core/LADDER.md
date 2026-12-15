# The ladder: where the log₂ n! argument breaks

Lean: `SortVsCheck/Restricted/Ladder.lean`, namespace `SortVsCheck.Restricted.Ladder`. Every theorem named below has `#print axioms` = [propext, Classical.choice, Quot.sound]. There is no sorry and no native_decide. The full build succeeds (5675 jobs).

Notation:
- n keys of w bits, with n ≤ 2^w, so that n distinct keys exist;
- CHECK = (n−1)(4w−3) + (n−2) = 4nw − 2n − 4w + 1, the general-B2 checker (`exists_checker_B2`);
- log₂ n! ≈ n log₂ n − 1.44 n, and log₂ n! ≤ n log₂ n ≤ n·w.

## Answer in one line

The count survives as long as **output keys are copies of input keys** (M0–M3). It breaks at **M4**, where output bits are copies of input bits of the same position. There every slice of the sorted output is a rearrangement of the input slice, and a fixed network of 3n − 2 bit selectors produces any such rearrangement (`slice_route`). The n! permutations stop being distinct routing tasks, and all the information moves into the control, which is a general circuit. So M4 equals general B2 up to O(nw) gates.

## The rungs

| rung | model | lower bound (proved) | best upper bound | ratio to CHECK | why the count applies / stops |
|---|---|---|---|---|---|
| M0 | comparator network; each block any B2 two-key sorter | ⌈log₂ n!⌉·(4w−1), w ≥ 2 (`Network.network_sorter_size_ge`) | Batcher, (n/4)·log₂²n blocks of ≤ 8w−3 gates (`two_key_sandwich`); AKS O(n log n) blocks | ≥ log₂ n!(4w−1)/(4nw) ~ log₂ n: grows (`network_sort_vs_check`) | each block has 2 options; reach ≤ 2^L (`reach_card`). M0 is the case \|opts\| = 2 of M2 (`ofComparator`, `ofComparator_step`) |
| M1 | blocks on ≤ k fixed positions, any rule (e.g. any k-key B2 sorter or selector) | n! ≤ (k!)^L (`m1_factorial_le`), so L ≥ log₂ n!/log₂ k!; cost ≥ L·S_k(w), with S_k(w) ≥ 2kw + k − 3 for k ≥ 3 (`sortFamBound_general`) | k-way merge networks; same order as M0 | ≈ (k/(2 log₂ k!))·log₂ n: grows for fixed k | a block permutes only its k positions: \|opts\| ≤ k! (`kperm_card`) |
| M2 | blocks at fixed positions permute keys; the choice is ANY function of the whole input (shared, adaptive control) | n! ≤ ∏\|opts_b\| (`pnet_factorial_le`); with \|opts\| ≤ P, n! ≤ P^L (`pnet_factorial_le_pow`). Data cost: a block that can move a key has its w output bits each depending on the control, so ≥ w data gates per block (modelling assumption, not formalized) | as M0/M1 with control shared | ≥ w·log₂ n!/(4nw·log₂ P) ~ log₂ n: grows | the count uses only the option sets, not how the choice is computed. **Shared control does not help: log₂ n! binary decisions remain, each moving a whole key** |
| M2′ | counting sorters (Koucký–Král compress/decompress) | — | O(n m²) for m-bit keys (n ≫ 2^m) | — | not on M0–M3: decompress generates output values instead of moving keys. As routing it is an M4 circuit (outputs are copies of a 0-source or a 1-source); as written it combines bits (adders), so M5. It first lives on **M4** |
| M3 | indivisible keys (Lin–Shi–Xie): a DAG of L selectors, each passing one of two earlier key wires; control is ANY function of the input; duplication allowed | n! ≤ 2^L (`selnet_factorial_le`); data cost w·L ≥ w⌈log₂ n!⌉ (`selnet_cost`) | comparator networks are M3 circuits (comparison = control, plus 2 selectors per comparator): O(n log n) selectors with AKS, so O(nw log n) | **grows**: w⌈log₂ n!⌉ ≥ c·CHECK from some n₀ on, for every c (`m3_ratio_unbounded`) | a configuration of the L selectors fixes which input key reaches each output. With n distinct keys, a sorter needs the routing τ⁻¹ for input order τ, so n! routings and at most 2^L configurations |
| **M4** | bit-sliced routing: output bit (r, j) is a copy of some input bit at position j, chosen by selectors with any control; bits are never combined | **only the general-B2 bound**: SORT_M4 ≥ SORT_B2 (M4 ⊂ B2 when selectors are B2 muxes) | SORT_B2 + 9(3n−2)w: data path (3n−2)·w bit selectors (`slice_route`, `sliced_sort_route`), each mux ≤ 3 gates, plus control = any B2 sorter | **no provable growth**. The control must emit ≥ ⌈log₂ n!⌉ selector bits, but ⌈log₂ n!⌉ ≤ n log₂ n ≤ nw = O(CHECK) | **here the count breaks.** Equal bits at one position are interchangeable. Each output slice is a rearrangement of the input slice, so one 0-source and one 1-source per slice suffice: chain0 brings a 0 to wire 2m, chain1 brings a 1 to wire 3m, and each output picks between them, 3n − 2 selectors in all. The permutation is no longer routed; it lives only in the control |
| M5 | general B2 (bits may be combined: XOR or coded sharing) | 2nw + n − 3 (n ≥ 3, `sortFamBound_general`); for n = 3, 7w − 1 | O(nw log n) (AKS + B2 comparators); short keys O(nk(w+k)) (Lin–Shi) | OPEN: `M5GrowthOpen` | also contains network coding. Li–Li no longer applies, since it was disproved in Oct 2026 preprints (NETCODING_STATUS.md) |

## The exact breaking point, stated precisely

- M3 → M4 changes one thing: the unit that is copied, a whole key or a single bit.
- With whole keys and distinct values, the routing map is forced to be τ⁻¹, which gives n! routings.
- With single bits, the routing map only has to hit some source with the right value at each output. By `slice_route` a fixed network with 3n − 2 selectors serves every target. The data-path cost drops from w⌈log₂ n!⌉ to (3n−2)w, and the lower bound for M4 is exactly the lower bound for general B2, up to O(nw).
- So **any proof of growth beyond M3 is a proof for general B2**. No intermediate rung is easier.

## The tag reduction on these rungs

With tags (`TagReduction.lean`) the permutation is written on output wires.
- **On M3** the tag bits travel inside the keys, so the routing must realize the permutation. This is consistent with the count.
- **On M4** the tags are constants. Each tag-slice output is produced from a 0-source and a 1-source by `slice_route`. The control must still produce ⌈log₂ n!⌉ bits of information, but that costs at most ⌈log₂ n!⌉ ≤ nw gates, which is O(CHECK). So the tag argument gives no growth on M4.

## Open rungs (named Props)

- `M5GrowthOpen`: the sorter/checker ratio is unbounded in general B2 for w ≥ ⌈log₂ n⌉. Open. By `sliced_sort_route`, M4 growth is the same statement up to O(nw).
