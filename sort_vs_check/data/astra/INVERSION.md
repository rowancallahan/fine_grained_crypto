# Inversion of sorting and checking

A sorter can be inverted on every input with zero gates. Its output is already sorted,
so returning it unchanged supplies a preimage. A B₂ sortedness checker can likewise be
inverted with one shared constant gate. Choose any rejecting input if one exists.
Replace its zeros by the supplied decision bit and its ones by the constant true.
This gives a rejecting input for false and the sorted all-ones input for true.

In `SortVsCheck/AstraInversion.lean`, lines 18–26 prove full success and the exact
security threshold for any affordable section on the image. Lines 45–58 apply this
to sorting and lines 64–92 to checking. In each case `OneWaySecure` holds exactly
when ε ≥ 1 at the stated budget.

A sorting-derived construction still needs to prove that every budgeted circuit
finds **any** valid preimage on at most ε of uniformly sampled inputs. For a function
depending only on the multiset, cheaply decoding the sorted keys would already break
security. A lower bound on computing sorted keys from an arbitrary ordering leaves
that decoding problem open.

`lake env lean SortVsCheck/AstraInversion.lean` passed. All eight theorems reported
`[propext, Classical.choice, Quot.sound]` with `#print axioms`.
