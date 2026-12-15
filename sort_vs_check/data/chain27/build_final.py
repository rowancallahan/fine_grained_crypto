import re
s=open('final1.lean').read()
assert s.startswith("import SortVsCheck.Cell33FourBridge")
body=s[len("import SortVsCheck.Cell33FourBridge"):]
doc='''module

public import SortVsCheck.Cell33FourBridge

/-!
# `Four8`: the four-input truth tables need eight classes

Inputs `z 0 = b`, `z 1 = c`, `z 2 = a`, `z 3 = t`; outputs
`t ? bc : abc`, `t ? b∨c : MAJ(a,b,c)`, `t ? a : a∨b∨c`.

## Proof

Truth tables over `n` variables are natural numbers (`Rep`); a straight-line family is turned
into a list of normalised table classes (`GoodT`) in which each new class is a gate of two
earlier classes or variables (`sl_good`, `new_table`).  A generic reverse-search enumeration
(`enum`, soundness `enum_sound`) is then checked by `decide +kernel`.

1. Fix `t := 0`.  The restricted family is a three-variable straight-line family containing
   `AND3`, `MAJ`, `OR3`.  Exhaustive search (`classify3`, `hs3`): a family with at most six classes
   has class set exactly one of six explicit six-element sets `Flist`; in particular six classes
   are needed.
2. `t := 0` loses at least one class (`lost_one`, from `stepB`).  So if `N S ≤ 7`, the
   restricted family has exactly six classes, one of the sets in `Flist`.
3. For each `F ∈ Flist`, exhaustive search over four-variable families with at most seven classes
   all of whose `t := 0` images lie in `F` (or are trivial), covering `F`, and containing the
   three outputs: none exists (`hs4`, `noViol4`).
-/

@[expose] public section
'''
body=body.replace("namespace SortVsCheck\nnamespace Chain27","namespace SortVsCheck\nnamespace Chain27",1)
open('../../SortVsCheck/Chain27Four.lean','w').write(doc+body)
