# Task 2 — PLACE, MUX, and ranking

`origin/lead/two-key` at `837fb2d` introduced PLACE with binary rank advice and a size-preserving reduction from sorting. `origin/main` at `10dbaeb` has the same PLACE statements, adds a proved linear shared-address MUX lower bound, and records further one-bit routing experiments. The logarithmic PLACE lower bound remains open. The proposed fixed-advice MUX step fails, but a variable-prefix construction gives a valid linear transfer.

## Proved in the source

- `SortVsCheck/Place.lean:64`, `sort_ge_place`: ignore the advice and run the sorter on the keys. Any PLACE lower bound therefore transfers to sorting at the same dimensions.
- `SortVsCheck/Place.lean:82`, `PlaceLogOpen`: the target is `cnum * n * w * Nat.log 2 n ≤ cden * C.size` with `w ≥ Nat.clog 2 n` and advice width `Nat.clog 2 n`. The separation theorem at line 114 assumes this target and uses the checker upper bound of `4*n*w`. The threshold is `max n0 (2 ^ (4 * cden / cnum + 1))` with `cnum > 0`.
- `origin/main:sort_vs_check/SortVsCheck/MuxBound.lean:100`, `inputSupport_card_le`: at most `size + outputs` structurally read inputs. `mux_size_add_ge` (line 148) gives `size + w ≥ n*w`. `mux_size_add_ge_addr` (line 191) gives `size + w ≥ n*w+b` when `w ≥ 1` and every address bit position `k < b` satisfies `2^k < n`. The source notes report `propext`, `Classical.choice`, and `Quot.sound`.
- `MuxSharedOpen` (line 222) states the stronger `size+c ≥ 2*n*w` for a universal additive constant after a threshold in `n`. It remains open and would still supply a linear bound on one selected output.

At `98dae43`, main adds `SortVsCheck/Place2.lean:496`, proving a stronger two-key bound of `3(w−1)` by restricting to conditional swap. The construction below addresses general powers of two.

## Checked reductions

**Fixed advice.** The last paragraph of `data/external/place/mux_lean.md` cannot transfer MUX to PLACE as written. A fixed valid rank permutation fixes the source of each output rank. On that slice a single output word is a projection, so an independent shared address is absent. Varying advice while leaving the original entire keys arbitrary also fails since some of those pairs violate `PlacePromise`.

**Variable prefixes.** For `b = ceil(log₂ n)`, any permutation of ranks `π`, and arbitrary `t`-bit payloads `d_i`, feed keys `(π(i), d_i)` of width `b+t` with advice `π`. Each key's prefix and advice block use the same wires. All ranks are valid and distinct, and the keys sort by prefix alone. The low bits of output rank `r` give `d_{π⁻¹(r)}`. This gives a zero-gate input rewiring from any PLACE circuit to a circuit for arbitrary permutation routing of the payloads, with output projections. Conversely, a general permutation router at width `w` is a PLACE circuit at width `w`. A routing lower bound of order `n*t*log n` would therefore give the desired order for PLACE widths `w ≥ 2b` by taking `t=w-b`. This leaves the Task 2 range `b ≤ w < 2b` uncovered. A one-bit routing bound alone needs a direct-sum argument to extend to arbitrary payload width.

**Shared-address MUX special case.** For `n=2^b`, choose `π(i)=i XOR a`, where `a` is the MUX address. The rank-zero payload is `d_a`. Each advice and prefix bit is an address bit or its complement with the endian order adjusted as needed. At most `b` shared NOT gates suffice. The address-sensitive MUX theorem gives `PLACE(2^b,b+t) ≥ (2^b-1)t` for `t≥1` on paper. The bound has linear growth in the number of payload bits and does not prove the logarithmic factor.

**Ranking.** If ranking means returning the stable rank of each input key, sorting tagged keys `(x_i,i)` of width `w+b` gives the list of original indices in ascending rank order. This list is the inverse of the per-input rank vector used by PLACE. Converting it into per-input ranks requires an inversion circuit unless the ranking problem is defined to output the ordered list of indices. Conversely, per-input ranks followed by a router suffice to sort, and the total size includes both stages. PLACE already receives per-input ranks, so a lower bound on computing those ranks supplies no lower bound on PLACE by this composition. `SortVsCheck/Nand/RankIdentity.lean:245` is a separate output-bit identity. On its zero-prefix restriction, a designated key bit contributes precisely at the rank determined by the other keys' prefix-zero count. The identity describes how the output changes and supplies no circuit that recovers the full rank vector.

## Computational evidence

Run `python3 sort_vs_check/data/astra/place_mux.py` from the repository root to exhaustively check the variable-prefix MUX transfer for all addresses and payload assignments at `(n,t)=(2,1),(2,2),(4,1),(4,2)`. All 1,128 cases passed (8, 32, 64, and 1,024 respectively). The check verifies that the XOR ranks are a permutation, routing by rank sorts the constructed keys, and the rank-zero payload matches the addressed input word.

- `data/external/place/PLACE.md` reports stable-promise E1 bounds `PLACE(2,1)=2`, `PLACE(2,2)=6`, `PLACE(2,3)≥9`, `PLACE(3,1)=4`, and `PLACE(3,2)≥9`. The two-key construction costs `4w-2`. The three-key E3 construction costs `12w-2`, and the width-two E1 lower bound of 9 falls below the 11-gate checker. Stable-promise UNSAT lower bounds transfer because Lean requires correctness for every consistent tie order. Stable-promise SAT upper bounds need correctness checked on the extra tie rows. The numerical E1 permutation encoding in the SAT script is little endian within blocks, while Lean's `val` is most significant first. Reversing each advice block is a wire permutation.
- The additional main-branch slice experiments give exact one-bit promise-free routing cost 4 at `n=2`, a range 9–12 at `n=3`, and 9–20 at `n=4`. The Waksman counts describe a routing upper bound with switch-control computation charged separately. Switching-network lower bounds do not directly apply to unrestricted binary Boolean gates.

No Lean build, axiom query, or SAT rerun was performed, and no Lean statement was changed.
