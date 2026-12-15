# Exact-one-loss AND construction with active noncomparison classes

For every low width w≥3 there is a straight-line family computing the single-control sorting projection with exactly one class lost at t=0. Among its active non-output survivors, at most one has a zero function of the form op(f(a,b),u(c)) for Boolean f,u and a binary gate op, even up to complement. The construction makes no optimality claim about the zero sorter.

Set m=2^w, p=min(a,b), z=max(a,b), h=[c<z], l=[c≤p], g=¬t∧h and k=g∧l. Prepare p,z using any B2 circuit on a,b. Prepare h by OR'ing the singleton indicators (z=u,c=v) for u>v, beginning with (1,0) and (2,0), and prepare ¬l by OR'ing singletons for p<c. Build each singleton from separate one-word equality indicators. The only mixed classes introduced by these comparisons are the singletons and the indicated partial unions. They vanish when p=z=c, and the (p,c) comparison's mixed classes also vanish when p≥c.

For each bit j use these four two-product muxes. Signs and the Boolean gates have their usual meanings.

| Result | First term | Second term |
|---|---|---|
| X (maximum) | g∧z_j | ¬g∧c_j |
| I (inner mux) | g∧c_j | ¬g∧z_j |
| M (minimum) | k∧c_j | ¬k∧p_j |
| D (median) | k∧p_j | ¬k∧I |

Each result is the OR of its terms. At t=1 both g and k are zero and the result tuple (M,D,X) is (p,z,c). At zero the regions are L: c≤p and c<z, R: p<c<z, and H: c≥z. The tuple is respectively (c,p,z), (p,c,z), and (p,z,c).

## Distinct zero images

All comparisons below use ordinary function equality. Every listed zero function and every prepared singleton, partial union, or positive literal vanishes on the all-zero input. For arbitrary preparation gates on a,b or one word, dependence distinctions apply equally to their complements. The mixed p,c and z,c preparation gates can use the positive representatives described above.

On the diagonal p=z=c, the class k and the four terms with positive g or k vanish. For the other eight classes of bit j the diagonal equals the input bit j. Thus those eight classes only need pairwise comparison within the same bit. Their signatures on L, R, H are:

| Class | L | R | H |
|---|---|---|---|
| ¬g∧c_j | 0 | 0 | c_j |
| ¬g∧z_j | 0 | 0 | z_j |
| ¬k∧p_j | 0 | p_j | p_j |
| ¬k∧I | 0 | c_j | z_j |
| X | z_j | z_j | c_j |
| I | c_j | c_j | z_j |
| M | c_j | p_j | p_j |
| D | p_j | c_j | z_j |

On L take c=p=2^j, z=2^j+1 for p_j=c_j=1, and c=p=0,z=2^j for z_j=1. Each pair of these coordinate functions is distinct on L: use c=0,p=z=2^j to separate c_j from p_j and z_j, and c=p=0,z=2^j to separate p_j from z_j. This separates the four zero-on-L terms from the four results, and separates the results except I and M. On R, p_j and c_j are nonzero as functions and distinct. Use p=2^j,c=p+1,z=p+2 for p_j=1, and p=0,c=2^j,z=c+1 for c_j=1 and p_j=0. All choices fit even at the MSB for w≥3. This also separates I from M and leaves only the first two terms to compare on H, where z=0,c=2^j suffices.

The eight diagonal-bit classes cannot equal any mixed comparison preparation class because those vanish on the full diagonal. Nor do they equal functions of c alone, or functions of a,b alone. For the former claim, each of the four zero-on-L terms differs between the full diagonal at c=2^j and an L row with the same c. For I and M, keep c=2^j and compare the diagonal with p=z=0. For X and D, keep c=0 and vary p=z between zero and 2^j. For the latter claim, fix p=z=2^j and vary c between zero and 2^j for all classes except X and D. For X use p=z=0 and vary c between zero and 2^j. For D use p=0,z=2^j and the same two c values. Each such choice can fix a=p,b=z while c varies. Together these checks also exclude functions only of p or z, and hence all one-word preparation and input literals.

The diagonal-zero group contains h, k, and the terms h z_j, h c_j, k p_j, k c_j. At c=0 the two c-terms vanish, while h,k and the two other families each have a nonzero witness. At c=0,p=z=2^i the two other families both give δ_ij, distinguishing bit indices. Within the same index separate h z_j and k p_j by c=p=0,z=2^j. At c=p=2^i,z=2^i+1 the two c-families give δ_ij, and p=0,c=2^j,z=c+1 separates h c_j from k c_j. At c=0,p=z>0 with bit j zero, h and k are one while the corresponding z or p term is zero. Finally h and k differ on R. All classes in this group are nonzero, and vanishing on every full diagonal precludes equality to any nonzero literal or any nonconstant one-word function.

The three types k, k p_j and k c_j are not functions of (p,c), (z,c), or (a,b) alone. For (p,c) fix p=c=2^j and toggle z from c to c+1. For (z,c) fix c=2^j,z=c+1 and toggle p from 0 to c. For (a,b) fix a=b=2^j, and toggle c from 2^j−1 to 2^j for k and k p_j. For k c_j use a=2^j,b=2^j+1 and toggle c from 0 to 2^j. For k alone any bit j in these examples suffices. These classes therefore avoid all preparation classes. The h z_j and h c_j terms depend on c even at fixed a,b. For h z_j use z=2^j and change c from 0 to z. For h c_j use z=2^j+1 and change c from 0 to 2^j. They avoid the mixed (p,c) preparation by being nonzero on an L row with p=c. They also avoid every mixed h-preparation class. Each singleton has support of size one in the (z,c) space, while each term has support of size at least two there. Every partial union of at least two singletons contains (1,0) and (2,0). Neither term contains both. This completes the zero-image comparison for all mux gates and k.

The sole merger is g with the prepared h. Every other dependent gate listed above has a distinct, nontrivial zero image outside the independent preparation. Duplicates within that preparation have the same classes before and after fixing t and do not affect the count.

## Active survivors beyond comparisons

On the equal-pair domain a=b let v=a=b=p=z and write H_v=[c<v]. The zero functions of h and k both reduce to H_v. For each j, all eight product terms in the table reduce on this domain to one of

    H_v ∧ v_j,  H_v ∧ c_j,  ¬H_v ∧ v_j,  ¬H_v ∧ c_j.

For the last product use I=min(v,c), so ¬H_v implies I=v. All four functions have at least three distinct rows as functions of c when v varies. For the v_j products use v=0 and two distinct v with bit j set. For the c_j products use v=0, v=2^j+1 and v=m−1. The rows for H_v ∧ c_j have strictly increasing supports, witnessed by c=2^j and then by c=2^j+1 for j≥1 or c=3 for j=0. Complementing the threshold gives strictly decreasing supports within c_j=1. H_v itself also has at least three rows.

A function op(f(a,b),u(c)) has at most two rows on this domain, even up to complement. The only other non-output survivors that can be active are the inner mux bits I_j. For j below the most significant bit take v=0, 2^j, 2^(j+1). The rows of min(v,c)_j are distinct, as seen at c=2^j and c=2^(j+1). The most significant bit really does factor as z_MSB ∧ c_MSB. All independent preparation is inactive. Thus even counting every active non-output survivor, fewer than w−1 can have the proposed form. The gates g∧z_j and g∧c_j alone give 2w active survivors on a=b>c, by choosing the selected bit of z or c to be one with c<z.

This rules out a structural inference from one loss alone. The singleton preparation is deliberately expensive. The example leaves open WASTE and the stronger restrictions that optimality of the zero image might impose.
