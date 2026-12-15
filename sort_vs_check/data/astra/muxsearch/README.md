# Two fixed leading bits at width three

Put the remaining original leading bit `y` on the third key. Write
its other bits as `C,c`, and write `A,a` and `B,b` for the other two
keys. The seven-input problem computes the two low columns of the
three sorted keys. Fixing `A=C=0` gives a five-input problem with
at least three class losses.

The first nontrivial class that depends on `A` in a normalized order
has a gate that reads `A` directly, so it becomes trivial or merges with
an earlier class under `A=0`. The high minimum
`A & B & (y | C)` vanishes on the same restriction. If it is itself
the first class, use the second `A`-dependent class instead. The
high median ensures that such a class exists. Its gate has a parent
equal up to sign to `A` or to the first class, which becomes constant.
Thus both classes can be counted simultaneously. After `A=0`, the
high maximum on `y=1` equals `C`, so the first reader of `C` gives a
third loss.

The surviving high outputs are `q = y & B`, `r = !y & B`, and zero.
The three low outputs are

| `(y,B)` | Low outputs |
|---|---|
| `(0,0)` | AND, majority, OR of `a,b,c` |
| `(0,1)` | `a & c, OR(a,c), b` |
| `(1,0)` | `a & b, OR(a,b), c` |
| `(1,1)` | `a,b,c` |

A five-input bound of 12 would give 15 classes for the seven-input
problem. A bound of 13 would give 16. The verified result below gives
11 for the five-input problem and hence 14 for the seven-input problem.

## Small synthesis instances

Start every normalized derivation with `q,r`. Both are obligatory
classes and their gates are available directly on input wires. Under
each of `y=0` and `B=0`, these two classes disappear, and the low
outputs become the four-input problem in [the width-two
study](../six/README.md), which requires eight surviving classes. Moreover, some first low-output
consumer of `B,q,r` must exist because the lows depend on `B`. It becomes
nonnew together with the two high outputs under `B=0`, giving the
five-input bound 11 directly. The SAT projection constraints therefore require at least eight
fresh nontrivial classes under each fixing. They only use the
eight-class bound and do not require six-family classification.

A candidate of size 11 has at most one further lost class on each
projection. Count immediate consumers of `B,q,r` on `B=0`, and of
`y,q` on `y=0`: all named parents become constants and distinct
consumers are simultaneously nonnew. Each set of consumers therefore
has size at most one.

After trimming gates that do not lead to low outputs, `q` cannot be
consumed. Its consumer would be the unique consumer from both sets,
so with lows fixed the three outputs could take at most two values
through this single wire. They take three different values when
`a=1,b=c=0`. Nor can `r` be consumed. If its consumer does not also
read `B`, then with `y=1` this would erase all dependence of the low
outputs on `B`. If its consumer reads both `B` and `r`, then
sensitivity to `B` at both fixed values of `y` forces that gate to
equal `B) up to sign. This is a trivial class and gives no consumer
in the normalized derivation.

It follows that any size-11 candidate has precisely one direct low
reader of each of `y` and `B`, neither high output feeds the low
logic, and their single reader columns must change on each edge where
the outputs change with that input. Every low output follows both
readers, since each depends on both variables and its cofactor pairs
are nonconstant, distinct and noncomplementary under each control.
The latter observation excludes a low output being the first reader.

A second optional constraint uses the six-family enumeration directly.
Setting both controls to zero yields the one-bit sorter. If the image
has six classes, all projected nontrivial gate columns belong to one of
the six enumerated families. Otherwise the image has at least seven
classes. The SAT clauses take the disjunction of these possibilities.

## Reproduce

Use Python 3 and `python-sat==1.9.dev27` from `sort_vs_check`.

```sh
python3 -B data/astra/muxsearch/five.py 10 --projections
python3 -B data/astra/muxsearch/five.py 11 --projections --single-readers --budget 500000
```

A solver result of `None` means the conflict budget expired. The
ten-gate check returns UNSAT at 29,655 conflicts with a budget of at
least 30,000. No UNSAT trace is emitted.

With size 11, the single-reader instance and the
`--single-readers --six-families` instance both exhaust 500,000
conflicts without a decision. The latter has 5,281 variables and
32,137 clauses. No Lean certificate or build was run.

In the obstacle ledger, the paper reduction addresses O2 (XOR
masking) by counting simultaneous collapses of direct consumers,
including consumers whose surviving functions merge with earlier
classes. The unresolved size-11 case is the one-class slack case
relevant to O6 (self-similar tight cases). Restricting to 32 rows
and adding the two projection constraints mitigates O8 (exact
search size), but the bounded search does not settle this case.

## Exact seven after both fixings at size 11

For a hypothetical size-11 solution, (B=0) kills `q,r` and the first direct low-logic consumer of a controlled parent. The two high classes and this third class are distinct. The residual has at most eight classes and the four-input lower bound forces eight. Fixing the remaining control to zero kills at least one more class because some four-input low output depends on that control. Thus the common (B=y=0) projection has at most seven classes. The one-bit sorter gives at least six.

If the common projection had six classes, it would be one of the six normalized one-bit families. `compat.py` tests each family as the eight-gate four-input size bound's control-zero image. Exactly two families are feasible in the canonical orientation, and each contains both pair classes for the two keys whose tops were already zero. CaDiCaL and Glucose agree on all six cases, and the SAT witnesses are checked as Boolean tables and normalized gate derivations. To give exact size six, it suffices in the encoding to constrain projected classes to a candidate family because the one-bit lower bound forces all six to occur. The (y=0) orientation exchanges the low coordinates `b,c` relative to (B=0). Neither of the two feasible families is feasible in both orientations under this exchange, which excludes a six-class common projection. The common projection therefore has **exactly seven classes at size 11**. At size 12 the same argument admits eight classes in the common projection. It supplies no exact-seven restriction there.

`--exact-seven` makes first-occurrence flags equivalent to being distinct from every earlier common-projection column. With both controls zero, the columns for the fixed controls already represent the constant, and normalization at row zero handles complements. There are nine slots after `q,r`. Exactly two are nonfresh on the common projection. Use `--nonfresh-slots X Y` with (1≤X<Y≤9) to prescribe those slots as one of 36 disjoint, exhaustive cubes. These are case splits, with no assumption that the full function is symmetric in the controls. The optional omission experiments for pair classes in the seven-class case both timed out at a 15,000-conflict budget, so no such pair-presence claim is used to prune the cubes.

From `sort_vs_check`, with Python-SAT 1.9.dev27 available:

```sh
python3 -B data/astra/muxsearch/compat.py --check-freshness
python3 -B data/astra/muxsearch/compat.py --solver glucose4
python3 -B data/astra/muxsearch/five.py 15 --projections --six-families --positive-control
python3 -B data/astra/muxsearch/five.py 10 --projections --budget 30000

# Example size-11 cube for a future run
python3 -B data/astra/muxsearch/five.py 11 --projections --single-readers \
  --exact-seven --nonfresh-slots 1 2 --budget 500000
```

The positive control is a direct 15-gate construction including `q,r`. Its tail gate uses the complement of the existing `r` wire, so it does not need a separate guard slot. The fixed-table freshness check rejects common images of size six and eight, accepts seven, and checks both polarities of each flag. The size-ten rerun returned UNSAT at 29,655 conflicts. No size-11 or size-12 search was rerun here. The joint incompatibility still relies on four small solver UNSAT results, alongside the finite family enumeration, and this checkpoint did not produce proof certificates for those results.

## Complete size-12 split

At size 12, the same two restrictions lose at least four classes in total. Under `B=0` the two fixed high outputs and a first low-logic reader collapse. The remaining control still affects the residual, so its first reader supplies at least one more loss when fixed to zero. Hence the common image can have at most eight classes. The one-bit sorter supplies the lower bound of six. These counts use neither the size-11 unique-reader premise nor the size-11 six-family incompatibility.

There are ten slots after `q,r`. Select six, seven, or eight common classes with `--common-size`. Use `--nonfresh-slots` to specify all four, three, or two nonfresh slots respectively. The resulting full partition has 210, 120, and 45 disjoint cubes, for 375 in total. The SAT encoding uses the same biconditional freshness flags as at size 11. A satisfying model is checked directly against the prescribed count and slot pattern.

For a coarser split, `--freshness-prefix` specifies the initial slots, with `F` for fresh and `N` for nonfresh. Without `--common-size`, it retains the entire common-size range from six through eight. All eight three-character prefixes give a disjoint exhaustive partition, with 8–91 full slot patterns per prefix. Pattern counts are not predictions of solver run time. The prefix may also be combined with a selected common size, and infeasible prefix/count combinations are rejected.

From `sort_vs_check`:

```sh
# Run with Python-SAT installed as above.
python3 -B data/astra/muxsearch/compat.py --check-freshness

python3 -B data/astra/muxsearch/five.py 12 --projections --common-size 6 \
  --nonfresh-slots 1 2 3 4 --budget 100
python3 -B data/astra/muxsearch/five.py 12 --projections --common-size 7 \
  --freshness-prefix NF --budget 100
python3 -B data/astra/muxsearch/five.py 12 --projections --common-size 8 \
  --nonfresh-slots 1 2 --budget 100
python3 -B data/astra/muxsearch/five.py 12 --projections --freshness-prefix FFN --budget 100
```

The validation checks each fixed-table freshness flag and exact count, enumerates all 375 full patterns, and independently checks the eight-prefix partition. All four size-12 smoke calls returned unknown at the stated budget. They provide no SAT or UNSAT result for size 12.

## Independent size-11 cube cross-check

All **36 of 36** size-11 cubes returned UNSAT in a serial, single-CPU run with Python-SAT 1.9.dev27 and `cadical195`. The sum of cube elapsed times was 98.122 seconds. The largest conflict count was 488,404 under a 500,000-conflict per-cube budget. Each cube used `11 --projections --single-readers --exact-seven --nonfresh-slots I J --budget 500000` and had 5,387 variables and 27,983 clauses. The recorded pairs agree exactly with every two-element subset of slots 1–9. No SAT witness appeared.

Run or resume from `sort_vs_check`:

```sh
python3 -B data/astra/muxsearch/run_eleven.py \
  --log /tmp/astra-eleven-replay.jsonl --seconds 350 --budget 500000
```

The runner records the exact flags, encoder digest, solver, CPU affinity, UTC start times and per-cube elapsed time in JSON Lines. It skips completed UNSAT cubes for the matching configuration, prioritizes unattempted cubes, and stops on a SAT model after the encoder's direct normalized gate and output checks. Use a different log path for a fresh replay. The recorded log SHA-256 is `40c31143a7701fc5b57c8c2f82c4c6d2897865a3d5a5a2af7884edafe7191955`.

This verifies the size-11 result computationally in the exact-seven encoding. The result uses the previously checked four-input bounds, size-11 single-reader exclusions, and joint six-family incompatibility to justify completeness. No UNSAT certificates were emitted or checked, and this run gives no size-12 result.

## Independent size-12 common-size-eight checkpoint

Run or resume the two-nonfresh-slot cubes from `sort_vs_check`:

```sh
python3 -B data/astra/muxsearch/run_twelve.py \
  --common-size 8 --log data/astra/muxsearch/twelve-eight-cubes.jsonl \
  --seconds 350 --budget 500000
```

The size-12 runner reuses the single-CPU JSON Lines runner. It visits pairs in reverse lexicographic order on the first pass, based on the lower cost of later nonfresh slots in the size-11 experiment. Each invocation uses only `12 --projections --common-size 8 --nonfresh-slots I J --budget 500000`. On resume it skips matching UNSAT results and prioritizes unattempted cubes. Its configuration key distinguishes the encoder, solver, and selected common size. Select `--common-size 6` or `--common-size 7` and a corresponding log path to schedule all 210 four-slot or 120 three-slot cubes later. Coverage of the three cube generators was checked against exhaustive freshness patterns.

The bounded common-size-eight checkpoint resolved 27 of 45 cubes as UNSAT. The other 18 remain open in its log, with no SAT witness or checked UNSAT certificates.

## Size-12 prefix replay

The independent prefix run starts one solver at a time on one CPU and covers every three-character freshness prefix. It uses `--projections --freshness-prefix` and no selected common size or size-11 cuts. Exhaustive enumeration confirmed that each of the 375 valid flag patterns belongs to exactly one prefix.

```sh
python3 -B data/astra/muxsearch/run_twelve.py \
  --prefixes --log data/astra/muxsearch/twelve-prefixes.jsonl \
  --seconds 14400 --budget 10000000
```

Resume from the same JSON Lines file after the existing process exits. The run does not generate proof certificates.

### Refining the five unknown prefixes

The initial run returned UNSAT for NNN, FFN and FFF, and unknown for NNF, NFN, NFF, FNN and FNF. Its original log is unchanged. The refinement enumerates 37 feasible length-six prefixes under only those five unknown prefixes, ordered by the number of possible suffixes. Exhaustive enumeration verifies that they partition exactly the 213 remaining freshness patterns. The search uses only the size-12 projection constraints and the chosen prefix.

```sh
python3 -B data/astra/muxsearch/run_twelve.py \
  --refine-unknown --log data/astra/muxsearch/twelve-refined.jsonl \
  --seconds 14400 --budget 2000000
```

Resume with the same log after the process exits. The 213 patterns include three FNF patterns already excluded by the earlier common-size-eight run. The union of both initial runs covers 165 distinct patterns. No certificates were checked.

### Full patterns still uncovered

The runner reads the three unchanged size-12 logs, verifies the configuration and UNSAT entries, and subtracts their union from all 375 feasible patterns. Independent enumeration found 148 remaining patterns (96 with six fresh classes, 44 with seven, and eight with eight). The search tries later nonfresh slots first as a cost heuristic.

```sh
python3 -B data/astra/muxsearch/run_twelve.py \
  --uncovered --log data/astra/muxsearch/twelve-uncovered.jsonl \
  --seconds 21600 --budget 1000000
```

Resume against the same JSON Lines file after the process exits. No UNSAT certificates are checked.
