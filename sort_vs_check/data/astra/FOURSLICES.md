# Four slices after two more leading-bit fixings

This is a paper reduction. Write the three width-`w+2` keys, after two original top-zero fixings, as `(0,A,a), (0,B,b), (y,C,c)`, with `a,b,c` arbitrary `w`-bit words and `w≥1`. Fix `A=C=0`. The nontrivial upper outputs are `q=y∧B` at rank 1 and `r=¬y∧B` at rank 2, using zero-based ranks. The remaining upper outputs are constants or the input `y`. The three low output words are

| `(y,B)` | Outputs |
|---|---|
| 00 | `sort(a,b,c)` |
| 01 | `min(a,c), max(a,c), b` |
| 10 | `min(a,b), max(a,b), c` |
| 11 | `a,b,c` |

Each row follows by sorting the two-bit prefixes, then sorting within each tied prefix. The sufficient target for a chosen width-`w` lower bound `L(w)` is that every straight-line B2 family for these outputs and `q,r` has at least `L(w)+7` nontrivial classes modulo complement. A stronger sufficient target is loss at least seven relative to that same family's joint zero projection. An absolute target with one fixed `L(w)` does not give `MuxResidualLower` quantified over arbitrary previous-width bounds. At `w=1` with seed six, the absolute target is exactly the `Five13` statement in Cell35Bridge.

## Transfer and seeds

The two extra fixings cost at least three before the four-slice target. The upper minimum is `A∧B∧(y∨C)`, constant under `A=0`. The upper median is a different nontrivial class depending on `A`, as seen by taking `B=0,y=1` and comparing the two outputs there. Apply the argument of Cell35Bridge's `two_kill`. In a class-normalized topological derivation take the earliest `A`-dependent class outside the minimum class. A dependent parent is the literal `A` or the minimum class, and either becomes constant. Thus the gate becomes trivial or coincides with an earlier projected class, independently of the minimum's loss. After `A=0`, the upper maximum equals `C` at `y=1` and is nontrivial (it equals `B∨C` at `y=0`). The first `C`-dependent class loses one under `C=0`.

For a width-`w+2` sorter with some single-top loss at least three, dualize if the selected fixing is to one. The `twoTopZeroW_loss` argument supplies a distinct second top-zero fixing with total loss at least six. Together with the extra three and the four-slice target, this gives `L(w)+16`. In the other branch, all single-top losses are at most two. The proved L8 theorem supplies an eight-loss peel to width `w+1`. This branch gives `L(w+1)+8`, so reaching `L(w)+16` requires `L(w+1)≥L(w)+8`. A seven-step bound alone supplies only `L(w)+15` here.

Consequently the target for `L(v)=8v−4` propagates that line by simultaneous induction from two adjacent seed widths. Widths 2 and 3 have the required seeds 12 and 20 from the existing bounds, so only the targets with `w≥2` are needed for this line. For the stronger line `8v−2`, the corresponding seeds are 14 and 22. Width two has 14, and `Five13` suffices for 22 at width three by Cell35Bridge. The two-step arithmetic in the large-loss branch alone cannot propagate either line.

## Four unconditional losses and constraints on a shortfall

Use a topological derivation of distinct normalized nontrivial classes, with constants and literals free. Move `q,r` to the front since each has a direct input realization. A gate whose restricted output is trivial or equals an earlier restricted class contributes one loss, even when that earlier class itself merges farther back. This uses the first occurrence of every surviving class.

Write `P_B,P_y` for the single-control zero images, `U` for the joint image and `T` for the original four-slice family. Let `d_i=N(T)−N(P_i)`, `x_i=N(P_i)−N(U)` and `d=N(T)−N(U)=d_i+x_i`.

* On `B=0`, both `q,r` are zero. Some later gate reads `B,q,r` directly since the low outputs depend on `B`. Every such gate becomes unary or constant, so if their set of class indices is `D_B`, then `d_B≥2+|D_B|≥3`.
* On `y=0`, `q=0` and `r=B` are trivial. Some later gate reads `y` or `q`, because on `B=0` the low outputs still depend on `y` and `r` is identically zero there. Every direct reader of `y,q` becomes unary or constant on `y=0`. With reader index set `D_y` this gives `d_y≥2+|D_y|≥3`. Reading `r` alone does not qualify for this count.
* Each single-control image still has a nontrivial low output depending on the remaining control. For example, with `a=b=0` and `c` nonzero, changing `B` at `y=0` moves `c` from maximum to median. With `a=c=0` and `b` nonzero, changing `y` at `B=0` moves `b` from maximum to median. A median bit witnessing the change also takes value one for all-one lows at the control-zero setting, so it is neither a control literal nor a constant. The first dependent normalized gate supplies `x_B,x_y≥1`. Thus `d≥4`, and the four-slice size is at least `L(w)+4`.
* In the joint zero projection all controlled parents named above are constant. Thus `d≥2+|D_B∪D_y|`. In particular five distinct indices in their union already suffice for seven losses. For any shortfall with `d≤6`, both excess losses `x_B,x_y` lie in `[1,3]`, both `d_B,d_y` lie in `[3,5]`, and the reader union has at most four indices. More precisely, `|D_i|+x_i≤d−2≤4`. If independent bounds on the two projected sizes give excesses `N(P_i)−L(w)≥e_i`, then `N(T)≥L(w)+max(e_B+d_B,e_y+d_y)`. Adding the two excesses would require a separate disjointness argument because the two restrictions can lose the same original classes.

The gap is to force three more classes beyond the four-loss baseline, either through stronger single-control size bounds or through additional simultaneous losses. The constraints above leave cases such as `d_B=d_y=3` and `x_B=x_y=1` unexcluded. A tight last-control zero loss admits the masked form described in AstraTight. Its many losses on the one slice concern a different restriction and cannot be added to the zero-path count. No general four-slice `+7` bound is established here.

## When each first fixing loses exactly three

Suppose `d_B=d_y=3`. Each reader set above is a singleton. They are distinct, since otherwise for fixed low words the entire low output would factor through one Boolean gate. For `a>b>c` the four rows give four distinct permutations when `w≥2`. Even at width one, `a=1,b=c=0` gives three different tuples.

No gate after the two high outputs can read `q`, since that would belong to both sets. The sole B-side reader must read `B` itself because at `y=1` we have `r=0` and `q=B`, but `q` is already unused and the low outputs still depend on `B`. If it also reads `r`, then its value as a function of `B` must change for both fixed y values. Its value at `B=0` is the same for both, forcing it to equal B up to sign everywhere, contrary to nontriviality. Thus r is unused as well. Only one gate reads each raw control.

The earlier of these two gates therefore has a control-independent partner. If it is an AND-type gate up to signs, the partner must enable the gate wherever switching that control changes a low output for either setting of the other control. For B this includes every triple with `b < max(a,c)` by comparing rows 00 and 01. For y it includes every triple with `c < max(a,b)` by rows 00 and 10. Neither enabling region fixes any individual low bit for `w≥2`. For the distinguished word, use zero or a single set bit below an all-ones competitor. For any other word, set the distinguished word to zero and the remaining competitor to all ones. Thus a literal partner is impossible for this earlier AND-type reader. This argument leaves nonlinear partners and XOR readers open.
