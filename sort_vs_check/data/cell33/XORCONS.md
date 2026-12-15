# XORCONS: do both earliest consumers of an XOR mask gate survive at t' := 0?

Script: `xorcons.py` (on `h3check_impl2.Fam`; run `python3 xorcons.py --pad`), full output `XORCONS.out`.
For each family, each key i and ordered pair (t, t') of the other two tops: S3 = S|top_i:=0|t:=0 (restricted gate by gate:
gate k's table is `upd(upd(tab_k, top_i, 0), t, 0)`, so the restricted straight-line circuit keeps the original gate ids), loss = N(S3) - N(S3|t':=0).
Only instances with loss exactly 1 are kept (Mask.Masked via h3check_impl2.masked is also evaluated when the family has < 300 gates).
Mask gate g = a gate reading wire t' directly, op in {xor, xnor}, partner independent of t', nontrivial in S3.
Consumers = later gates reading g. Status of a consumer after t' := 0: `trivial`, `collides` (its after-key equals the after-key of a
gate of a different before-class), or `survives` (nontrivial and injective).

## Result: the obstruction "both earliest consumer branches of g survive injectively" is REFUTED by an example

**isolated_example_xor.json** (n=3, w=2, 57 gates, SL and IsSort checked), instances (i=0, t=bit 2, t'=bit 4) and (i=1, t=bit 0, t'=bit 4)
(identical gate-level picture), N(S3)=13, N(S3|t'=0)=12, loss 1, Masked = True.
* The only nontrivial direct reader of t' (wire x4 = key2.bit0) is **g2 = xor(x4, g0)**; the other readers (g16, g50) are trivial in S3.
  Partner h = g0 is nontrivial and t'-independent.
* g2 at t' := 0 equals h's class (this is the lost class; loss 1).
* Earliest nontrivial consumers of g2: **g5 = and(g2, g4)**, **g8 = and(g2, g7)** (then g11 = and(g2, g10)), distinct classes, other inputs
  nontrivial and independent of t'. Before t' := 0 each depends on t'; after t' := 0 each is nontrivial and collides with no other class: **both survive injectively**
  (so does g11).
* Max block (key 2 output, bits g50 = bit0 (the top, equals t' / trivial after zeroing) and **g56 = bit1, the low bit**): g56 is nontrivial, depends on t',
  and stays nontrivial after t' := 0. So the maximum-rank low output is present.
* Padded variant `dupCons` (duplicate each consumer of g2 with a different partner, 60 gates, SL+sort OK): loss still 1 (N(S3)=14 -> 13), Masked True, same g2,
  earliest consumers g5, g8 both survive; the added gate g57 = and(g2, x5) also survives. Also refutes.
* Padded `extraAND` / `extraXOR` consumers of g2 (extra gates with fresh partners) break tightness (loss != 1, 0 instances), so they are not valid padded variants here.

## Other families (no refutation there, for context)
* isolated_example_and, h4_iso: loss-1 instances exist (Masked True) but the mask is not a single direct XOR reader of t'.
* h4_iso_xor (i=0,t=2,t'=4 and i=1,t=0,t'=4): mask g71 = xor(t', x5), partner a bare input, so g71 becomes trivial at t':=0; its earliest consumer g72 becomes trivial, only g76 survives (not both). Padded variants (extraXOR, dupCons) keep this picture; extraAND breaks tightness.
* H3 lift (1317 gates; Masked not evaluated, too slow): 4 loss-1 instances, mask g651/g653 = xor(t', x1) with bare partner, one nontrivial consumer (g652/g654) which survives; no second consumer, so not both.
* machine_sort_*, hls_*: no loss-1 instance.

## Caveats
"Earliest two nontrivial consumers" were taken among distinct before-classes. The refutation is for the specific tight instance in isolated_example_xor; it shows both branches
can survive injectively while the max low output g56 is present, so the claim cannot be proved from tightness + XOR-type single reader alone (a bare-input partner, as in H4/H3, is what kills a branch there).
