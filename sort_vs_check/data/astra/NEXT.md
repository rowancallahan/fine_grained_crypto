# Width four: a literal-mask fanout bound

Suppose the exact 27-class width-four candidate fails the isolated-mask
step. Its all-zero top restriction is a 20-class width-three family
`T`. If the literal obtained from `g` is a leading input bit `l` of
`T`, at most **three distinct nontrivial classes of T** can have their
first occurrence computed with the original gate `g` as a direct parent,
in the restricted straight-line order. The count includes classes, so
arbitrary repetitions or complement copies give no extra allowance.
The same argument applies to any number of masks that all reduce to
`±l`, counting the union of their first-occurrence consumers.

Indeed, replay the original order after setting all original tops to
zero. The surviving output of `g` is `±l`. Fix `l := c` for either
`c`. Each indicated gate becomes a constant or a copy up to
complement of its other, earlier parent. Hence all the indicated first
occurrences are simultaneously nonnew. If the earlier parent itself
is among the indicated gates, its still-earlier representative is
available by induction. Therefore four such classes would give four
losses in `T`. By `claimB8_kill`, that would peel the width-three
family to a width-two family of at most 12 classes, contradicting the
bound 13.

The allowance tightens to **two** if an additional class, such as the
rank-AND top output when `c = 0` or rank-OR top output when `c = 1`,
is known to become nonnew and lies outside the counted set. Thus a
candidate derivation with three such surviving consumers must have the
first occurrences of *both* these top output classes among the
consumers. In that case their other parent must, on the nonconstant
slice of the leading bit, restrict to the AND or OR of the two other
leading bits (up to complement).

This is a paper obstruction for exact width-four candidates. It does
not establish a lower bound on the required number of consumers of
the mask, and gives no constraint of this strength when the literal
is below the leading column of T. No build was run.
