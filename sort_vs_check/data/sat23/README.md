# Cube-and-conquer for SORT(2,3) at s=13 (SAT-checked, not a Lean proof)

Files: enc.py (CNF build/decode), cubes.py (cube enumeration), make_manifest.py, run_chunk.py, check.py, run.py (verify).

**Cubes.** Gate i (i>=N) has input pair (j<k<i) and op code c in {1,2,3,4,7} (c=f01+2*f10+4*f11; normal non-degenerate).
A cube fixes (pair,code) of the first k gates. Enumeration (`cubes.gen_prefixes`) lists exactly the prefixes allowed by the
base CNF's own constraints on those gates: pair-validity, one-of-5 codes, consecutive gates in colex pair order (equal pair => strictly
increasing code), and E2 (a gate cannot read (j,g) / (k,g) if earlier gate g reads (j,k)).

**Completeness.** Every model of the base CNF assigns each of gates N..N+k-1 exactly one pair and one code (exactly-one clauses), and
satisfies the constraints used to filter, so its first-k-gate assignment is one enumerated prefix: the cubes cover all models.
A cube that times out is replaced by all its one-gate extensions (`status: split`), which partition it by the same argument.
`check.py` recomputes the root cubes and fails unless every root is UNSAT or split into fully covered children (it also fails on missing cubes).
Learnt clauses kept across cubes in one worker are implied by the base CNF, hence sound.

**Not used / caveats.** No a<->b swap or complement symmetry (soundness not proved). Soundness of the base encoding's symmetry
breaking (colex order, E1, E2 — inherited from data/search/sat.py) is assumed, not proved here; validated only by SORT(2,2) s=9 SAT / s=8 UNSAT.
Manifest deviation: cube list is regenerated deterministically (ids are prefix strings) instead of being listed; results go to `DIR/results/*.jsonl`.

**Usage.** `make_manifest.py DIR sort 2 3 13 3`; `run_chunk.py DIR --chunk k --of K --workers 4 --timeout 120`; `check.py DIR`.

**Outputs up to complement.** enc.py builds *normal* circuits (every gate has f(0,0)=0) and complements any target that is 1 on the all-zero input
(`comp`). Every sort output is 0 on the all-zero input, so no complementing is needed: given any B2 circuit with free output negation, push negations
into the gates (standard normalization, same size) to get a normal circuit; its outputs are 0 at the all-zero input, so each equals the target itself
rather than its negation. Hence "exists size-s circuit with outputs up to complement" <=> "exists normal size-s circuit with exact outputs", which is what the CNF encodes.
No output is an input wire (targets are non-trivial).

**Status (stopped by lead).** SORT(2,2): s=8 all 735 cubes UNSAT; s=9 SAT cubes found, circuits verified. SORT(2,3) s=13 (k0=3, 244,150 roots): sampled cubes take 49 s, 68 s, >100 s (cadical195),
estimate >= 1e7 CPU-s: infeasible, not run. SORT(2,3) s=17 not validated. Soundness of colex/E1/E2 symmetry breaking (inherited from sat.py) is assumed, not proved.
