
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

## Review and formalisation of Astra's SPLIT.md (k2 lead, 2026-12-16)

**Verdict: the proof is correct, and `TwoCmpNoShareOpen 0` is now PROVED in Lean.** It gives ≥ 4w − 2 = 2·(2w − 1), i.e. no overlap against the proved single bound.

**Review.** My earlier dead end (above) charged the *input edges* of each bit position. A copy gate of b_j defeats that, because b_j is then read only once. SPLIT.md instead charges, for each b-bit, its *first vertex of out-degree ≥ 2*, with output ports counted as edges. In my counterexample that vertex is the copy gate itself, so it is charged.
- Two b-bits cannot share a branching vertex. If they did, then with everything else fixed, the output pair would be a function of that one vertex's Boolean value, giving at most 2 tuples. But b ∈ {0, u, v} with a = c = u gives 3 tuples.
- The counting, Σ_v (outdeg − 1) ≤ g + r − m, is sound. Repeated pins (op(x, x)), dead gates and inessential inputs only help.
- I found no gap.

**Lean** (`SortVsCheck/BranchBound.lean`). There is no sorry, axiom or native_decide. I re-proved the statement by induction on the last gate, which avoids paths:
- `branch_bound`, the general lemma: for any B2 program with a port list P (repeats allowed), |E| + |S| ≤ size + |P|. Here:
  - E is the set of essential inputs (`Ess`);
  - S ⊆ E are inputs influencing ≥ 2 ports, counted with repetition (`Two`), and pairwise giving 3 distinct tuples with all other inputs fixed (`Three`).
  This is Astra's g ≥ m + |S| − r.
- Induction step (`step_bound`): delete the last gate L.
  - If L is not a port, drop it.
  - If L is a port k ≥ 1 times, replace those k ports by L's argument wires (at most 2). The old tuple factors through the new one, so E and the 3-tuple condition carry over.
  - An element of S can lose the ≥ 2 condition only if k ≥ 2 and it influences no other port. Two such elements contradict the 3-tuple condition (both would reach the ports only through L), so at most one is removed, and k ≥ 2 pays for it.
  - Base case: every essential input is a port, and every S-input is a port at least twice (`base_bound`).
- `twoCmpNoShare_zero : TwoCmpNoShareOpen 0` takes E = all 3w inputs (`twoCmp_essential`) and S = the w middle-key bits. Each middle-key bit influences both outputs (`unitKeys` witness), and any two satisfy the 3-tuple condition (Astra's `twoCmp_middle_three`). So 4w ≤ size + 2.
- `#print axioms branch_bound`, `twoCmpNoShare_zero` = [propext, Classical.choice, Quot.sound].
- Build: `lake build` gives "Build completed successfully (5691 jobs)". Sorries are unchanged.

**Still open.**
- `TwoCmpNoShareStrongOpen` (against CMP = 4w − 3): the base 4w − 3 itself is open.
- The (2n−2)w − (n−1) bound for n − 1 adjacent comparisons and the E3 bound 6w − 3 from SPLIT.md follow from `branch_bound` with the witnesses given there. They are not formalised yet.
