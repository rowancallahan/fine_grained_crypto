#!/usr/bin/env python3
"""make_lean.py out.lean : entries listed in cases.json -> Lean file"""
import sys, json
from gen_lean import emit
HEAD = '''module

public import SortVsCheck.Defs

/-!
# Small cases: explicit `B₂` circuits for sorting and checking

Each circuit below was produced by a computer search (SAT encoding of "there is a `B₂` circuit with
`s` gates computing these outputs", Kojevnikov–Kulikov–Yaroslavtsev / Knuth style, solved with
CaDiCaL / Kissat) or by a hand construction, and is verified here by `decide +kernel`.

Only correctness and size are proved in Lean. Minimality is **not** proved here; the doc comment of
each circuit records what the external search established.
-/

@[expose] public section

namespace SortVsCheck.SmallCases
open Cslib.Circuits SortVsCheck

/-- A `B₂` gate applying `f` to wires `a` and `b`. -/
def g2 {n s : ℕ} (f : Bool → Bool → Bool) (a b : Wire n s) : Line (fullSignature 2 Bool) n s :=
  ⟨.fn fun v => f (v 0) (v 1), fun k => if k.val = 0 then a else b⟩

'''
cases = json.load(open('cases.json'))
body = ''.join(emit(c['circuit'], c['doc']) + '\n' for c in cases)
open(sys.argv[1], 'w').write(HEAD + body + 'end SortVsCheck.SmallCases\n')
