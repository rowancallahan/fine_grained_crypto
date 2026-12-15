# STATUS — AND-masked last top, non-literal partner (k8 lead)

Assignment (coordinator, 2026-12-15): core argument for 3 keys at all widths w ≥ W0 — the AND-type mask on the
last top t′ with a NON-literal partner h, in the tight masked case of MuxLowerOpen (double-zero residual exactly B+1).
Literal-partner case closed: AstraMaskLiteral.lean (twoTopZeroW_and_mask_no_literal).

## Log
- Started: helper on the angle "use large width — partner depends on few low bits (sorter-preserving restriction makes it
  a literal at amortised cost) or has a large cone (extra killed class)". Results will be appended below.
- Known relevant facts from earlier k8 work: XORCONS.md (XOR consumers can both survive in non-tight families);
  ISOMASK_AND.md (agreement fails: h = [K' < max(K_i,K_t)] is consistent with all outputs); symmetry check: minimal
  families need not be symmetric under swapping two keys (3×1 comparator network (0,1),(1,2),(0,1)).
- Redirected helper to the outside helper's four-slice setting (data/astra/FOURSLICES.md): first check its +4 proof and the
  "exactly three" tight-case analysis, then small-w search for tight four-slice families (d_B = d_y = 3, x_B = x_y = 1,
  AND non-literal partner or XOR reader).
