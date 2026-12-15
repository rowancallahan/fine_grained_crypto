# OAIMin: trimmed copy of the OAI port

`OAIMin/` is a copy of `OAI/` (the Lean 4.37 port of the import closure of
`OAI.LinearAlgebra.MatrixExponent.BatchDescent.Hard`, from openai/math, Apache-2.0, see `NOTICE`
and `../OAI_PORT_CHANGES.md`) from which everything not needed by `OAIExtMin.distinct_lower_bound`
(and the three final theorems in `OAIExtMin/Discharge.lean`) has been deleted.
`OAI/` and `OAIExt/` are untouched.

## What was changed (and nothing else)

* Module names: `OAI.X` -> `OAIMin.X` in file paths and `import` lines only.  Namespaces and
  declaration names inside the files are unchanged (`namespace OAI.LinearAlgebra...` stays).
  Consequence: `OAI` and `OAIMin` cannot be imported into the same environment.
* Deletions of whole top-level commands (declarations, plus a few auxiliary commands that
  referred to deleted declarations: `variable` binders, `include`/`omit` names, `open` of
  namespaces that no longer exist, `local notation`s, `attribute [instance]` of deleted fields,
  and empty `namespace`/`section ... end` scopes), and deletion of unused/implied `import OAI...`
  lines (an import of a deleted file is replaced by that file's own imports; imports implied
  transitively or not needed by any kept declaration are dropped; Mathlib imports are kept).
* Where a `variable`/`include`/`omit`/`open` command had to be partially deleted, it was split into
  one command per binder/name and the failing ones removed; when nothing was removed from such a
  command the original text is restored.
* No statement, proof or definition text was edited.  No `sorry`, `axiom`, `native_decide`,
  `set_option` was added.
* `OAIExtMin/{DistinctCircuit,Discharge}.lean`: copies of `OAIExt/*` importing `OAIMin`;
  namespace `OAIExt` -> `OAIExtMin`; the three final theorems live in `SortVsCheck.Min`
  (`SortVsCheck.Min.distinctLowerBound_holds`, `...sort_check_ratio_unbounded_proved`,
  `...sorter_lower_proved`), so they do not clash with the originals.
* `lakefile.toml`: `[[lean_lib]]` entries `OAIMin`, `OAIExtMin` (not default targets).

## Method

1. Closure.  `trim_tools/deps.lean.txt` (run with `lake env lean` from `sort_vs_check`, oleans of
   `OAIExt` built) computes the used-constant closure (`ConstantInfo.getUsedConstantsAsSet`)
   starting from every constant of `OAIExt.DistinctCircuit`/`OAIExt.Discharge`, plus
   * all `instance`/`@[simp]` constants of modules that are already used
     (`extra_roots.txt`) and all `instance` command chunks of such modules
     (`extra_chunks.tsv`): their use by elaboration is not always visible in the final terms
     (e.g. a scoped instance unfolded by defeq), and a few declarations that tactics mention
     syntactically (`simp [foo]` with an unused argument; `extra_roots.txt` also holds those).
   Every constant is mapped to its declaration range (`findDeclarationRanges?`, falling back to
   the parent name for `_proof_n`, `match_n`, `eq_n`, ...), and the closure is completed per
   source chunk: if any constant of a chunk is used, all constants of that chunk are, so the kept
   chunk is self-consistent.
2. Rewrite.  `trim_tools/chunk.py` splits each file into top-level commands (docstrings, attributes
   and `... in` prefixes are glued to the following command; `mutual` blocks are one chunk).
   `trim_tools/trim.py` keeps declaration chunks that contain a used declaration start line,
   keeps all non-declaration commands, drops files that end up without any declaration or
   global (non-`local`) command, rewrites imports, drops empty scopes and prunes imports
   (`modrefs.tsv`: for every module the modules of constants its kept declarations reference).
3. Repair loop.  `drv.py` compiles in dependency order with plain `lean` (3 processes, never
   `lake build`); `fix.py` maps each error to the command it falls into and drops it when it is an
   auxiliary command (`drop_cmd.tsv`, 68 entries at the end); unknown-identifier errors inside
   kept declarations were resolved by adding the declaration to `extra_roots.txt`
   (`restore.py`).  Import pruning is applied last (`prune_loop.sh`); 6 modules had to keep their
   unpruned import list (`noprune_mods.txt`, they depended on Mathlib only through OAI imports).
   (The scripts have hard-coded scratch paths; they are a record of the method, not a build step.)

## Statistics

| | OAI | OAIMin |
|---|---|---|
| Lean files | 309 | 196 (+2 in OAIExtMin) |
| lines (`wc -l`) | 168,336 | 82,341 |
| top-level declaration commands | 15,062 | 7,076 (3,842 theorems) |
| lines in declaration commands | 131,843 | 62,300 |
| size on disk | 8.0 MB | 4.0 MB |

Full from-scratch compile of all 198 modules: 6 min 16 s wall with 3 parallel `lean` processes.

## Checks performed

* All of `OAIMin` + `OAIExtMin` compile with `lean -DautoImplicit=false`, no errors, no `sorry`.
* `#print axioms` of `SortVsCheck.Min.distinctLowerBound_holds`, `...sort_check_ratio_unbounded_proved`,
  `...sorter_lower_proved`, `OAIExtMin.distinct_lower_bound` and
  `OAI.LinearAlgebra.MatrixExponent.BatchDescent.manyList_full`: `propext, Classical.choice, Quot.sound`.
* Deletion-only: `trim_tools/verify.py` checks that every non-import line of every `OAIMin` file occurs,
  in order, in the corresponding `OAI` file (whitespace-normalised; `variable/include/omit/open`
  fragments compared after their keyword): 196 files, 68,705 non-blank lines, 0 violations.
* Statements unchanged: all 18,579 constants of `OAIMin`/`OAIExtMin` were dumped (name, kind, hash of the
  printed type, hash of the value for `def`s; names `OAIMin->OAI`, `OAIExtMin->OAIExt`, macro-scope
  numbers ignored) and compared with the same constants of `OAI`/`OAIExt`.  All agree except
  (a) the three final theorems, which are renamed into `SortVsCheck.Min` (their statements are
  textually the same as in `OAIExt/Discharge.lean`, `#check` output identical up to the name),
  (b) 11 compiler-generated auxiliary constants (`foo._proof_n_k`, `Board._sizeOf_*`) whose
  numbering/binder hygiene differs because deleted commands shift macro-scope counters, and
  (c) 4 macro/notation auxiliary definitions whose mangled names embed the module name.

## Not trimmed / limitations

* Granularity is the top-level command: a `structure`, `inductive` or `mutual` block is kept
  whole if any part is used; `theorem`s inside a kept `structure ... where` etc. are untouched.
* Module docstrings (`/-! ... -/`), plain comments, inside kept scopes
  are kept (about 6k lines of docstrings).
* About 1.8k `variable` lines (1,790 commands), 528 `local notation`s and some `open`/`namespace`/`end` lines are retained because a kept
  declaration may use them; unused binders were only removed when they failed to elaborate.
* 6 modules keep their full (unpruned) import lists (`trim_tools/noprune_mods.txt`).
