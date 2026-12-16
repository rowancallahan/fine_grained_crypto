# Eight classes for nested majority

**Paper proof.** Let F = maj(a,b,maj(c,d,e)). Every SL family containing
F as a wire has at least eight nontrivial classes up to sign. This is
sharp since maj(x,y,z) = x XOR ((x XOR y) AND (x XOR z)) costs four
gates. The following is a guide to the argument. Earlier notes describe
the cases that were open at each stage.

1. The weight-six pure chain bound gives at least seven classes.
   Assume seven. Normalize by first occurrence and trim as in
   PAIRFIRST.md. Every fixing leaves at least five classes by
   canonicalTwoPair_fix_lower in AstraTwoPair.lean.
2. PAIRFAN.md counts three excess outgoing edges. Each raw input has
   at most two readers and a repeated input has only XOR-type readers.
   At least one input repeats. Only these initial fanout facts are
   needed, so the proof does not rely on the nonlinear gate budget
   in PAIRAFFINE.md.
3. PAIRFORM.md gives the key restriction. Any pair of probes extends
   to a majority triple. Switching AND to OR forces all three unary
   maps around the probes' meeting gate to change. This excludes
   three repeated inputs, when the derivation is a formula.
4. PAIRBRANCH.md excludes two repeated inputs and one shared gate.
5. For one repeated input, the first shared gate is a raw XOR by
   PAIRTWO.md. PAIRONE.md excludes fanout three. PAIRFINISH.md
   excludes two gates of fanout two by cutting at that first XOR.

The Lean theorem cmp_size_ge_three_of_canonical in AstraTwoPair.lean
takes exactly this eight-class bound as a hypothesis. Consequently
the paper argument gives CMP(w) ≥ 3w for w ≥ 3 in the full binary
basis. The eight-class bound itself still needs Lean formalization.
