
## Two comparisons on a shared key: {[a≤b], [b≤c]} (k2 lead, 2026-12-15)

Lean: `SortVsCheck/TwoCmpNoShare.lean`, namespace `SortVsCheck.JobCosts`. There is no sorry, axiom or native_decide.

**What "CMP(w)" is, as proved.** The proved single-comparison bound in B2 is only CMP(w) = 2w − 1, the essential-variable bound (`job2_lower`, `cmpLowerOpen_two_mul_sub_one`). 4w − 3 is the OPEN `TwoKeyCheckerTarget` (proved only at w = 1, 2).

**Proved:**
- `twoCmp_essential`: every one of the 3w input bits is essential for the pair.
- `twoCmp_size_ge`: size ≥ 3w − 2.
- `twoCmp_size_ge'`: size ≥ 2·(2w − 1) − w.

So against the proved CMP the overlap allowance is **c = w, which grows with w**. A constant c is NOT proved.

**Open (named Props):**
- `TwoCmpNoShareOpen c`: size ≥ 2(2w − 1) − c, measured against the proved CMP.
- `TwoCmpNoShareStrongOpen c`: size ≥ 2(4w − 3) − c, measured against the conjectured CMP. `noShare_of_strong` shows strong implies weak.
- Data (OVERLAP.md §4, SAT): exact 2 at w = 1 and 10 at w = 2, so c = 0 in both versions for w ≤ 2. w = 3 is not settled.

**Why the natural argument does not give a constant c (dead end, also logged in OBSTACLES O1):**
- **Fan-out counting.** 2·size = Σ fan-in, which gives size ≥ E_in + X − 2, where E_in counts input→gate edges and X is the excess fan-out of gates. If every bit position j had ≥ 4 input edges from {a_j, b_j, c_j}, this would give size ≥ 4w − 2 = 2·CMP, i.e. c = 0.
- **The per-bit claim is false.** Restrict to bit j, with the other bits equal and the lower bits 0. The circuit then computes ¬a∨b and ¬b∨c. A copy gate G = b∨0, together with O₁ = ¬a∨G and O₂ = ¬G∨c, reads each variable once: 3 edges, size 3.
  - In an unrestricted circuit, G is a genuine gate reading b_j and another bit, which becomes degenerate under the restriction.
  - Its excess fan-out can be credited to at most the 2 bit positions it reads, so Σ_j X_j ≤ 2X. That only yields roughly (E_in + 2X ≥ 4w and E_in ≥ 3w) size ≥ 3.5w − 2 (sketch, not formalized). That bound still grows in c.
- **Per-bit gate elimination.** Substituting a_j = b_j = c_j = 0 reduces to width w − 1 but kills only the readers of bit j (≥ 2 gates), i.e. 2 per bit. Getting 4 per bit needs the successor gates to die too, which is the same difficulty as the open single bound 4w − 3.
- **Blum–Seysen style (C(AND, NOR) = 2n − 2).** That proof characterizes all optimal circuits for very simple functions. Comparison is not symmetric, so I found no analogue.

**Verdict.** c = w (growing) is the best proved. A constant c (even against 2w − 1) is open. It looks no easier than the open single-comparison bound: both need more than about 1 gate per input bit, which no argument in the repo gives for comparisons.

Build: `lake build` gives "Build completed successfully (5679 jobs)". Sorries are unchanged. `#print axioms` = [propext, Classical.choice, Quot.sound] for `twoCmp_essential`, `twoCmp_size_ge`, `twoCmp_size_ge'` and `noShare_of_strong`.
