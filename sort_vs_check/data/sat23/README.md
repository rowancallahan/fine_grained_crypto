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
