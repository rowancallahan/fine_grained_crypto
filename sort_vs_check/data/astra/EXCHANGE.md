# Joint exchange in an optimal three-key sorter

Use width $w\ge1$, arbitrary binary Boolean gates, and cost $N$
counting nontrivial wire functions modulo complement. Let $\mathrm{OPT}(3,w)$
be the minimum such cost. Work with a derivation of an optimal family.
Keep the first occurrence of each class, use signed edges for later occurrences
of either polarity, and supply all trivial functions from literals or constants.
An incoming sign can be absorbed in the binary gate's truth table. This gives
one node per counted class in topological order. All $3w$ rank output classes
are nontrivial and distinct. They are symmetric in the three keys, so a
nonconstant one cannot be a literal. Different columns are distinguished by
equal-key rows. Within a column, choose words zero or a spike in that column
and vary the number of spikes. Outputs all vanish on the zero row, so these
witnesses distinguish classes modulo complement.

## One rank per chosen column

Choose $k$ columns and in each select its latest rank output in the fixed
topological order. Starting at all unselected outputs, trace backwards,
stopping at selected output nodes and at trivial inputs. Retain every reached
non-output class. Then at most $3k$ non-output classes are unretained.

Replay the retained classes and unselected outputs in the original order,
inserting each selected output at its original position with a fresh derivation.
For each column the XOR of the three sorted bits equals the XOR of the three
raw bits, by preservation of the multiset. Thus the selected output is the XOR
of the three raw bits and the two unselected ranks in that column, using
four binary XORs, of which at most three add non-output classes. The two
unselected ranks are roots of the trace and occur earlier than the selected
one. Every replayed parent is either retained, an unselected output,
a trivial input, or an earlier selected output supplied by its replacement.
This guards against cycles even when output gates feed across columns.
In particular the trace does not follow the *old* parents of a selected
output. If it did, it could miss the available savings.

If $D$ classes were unretained, the new cost is at most
$\mathrm{OPT}(3,w)-D+3k$. The selected outputs retain their old classes, and
any coincidence of a new intermediate with a class already counted can
only reduce the upper bound. Minimality implies $D\le3k$. The discarded
set is the complement of a single joint trace. Summing bounds from separate
traces would miss gates shared solely among the selected outputs.

## All three ranks in each of the top $k$ columns

For $1\le k\le w$, retain the backwards trace from all lower outputs,
stopping at every top-$k$ output. At most $\mathrm{OPT}(3,k)-3k$
non-output classes remain unretained. Indeed, the projection to the $k$
most significant bits is monotone, so the three projected words in sorted
order are exactly the output of sorting those three prefixes. Ties in the
prefixes leave the projected words equal. Compute a minimum sorter on
these prefixes directly from the raw prefix bits, and then replay the
trace. This sorter uses exactly $3k$ distinct output classes and at most
$\mathrm{OPT}(3,k)-3k$ other classes. The raw-coordinate lift preserves
the output functions as functions of all $3w$ bits. Precomputing the
prefix sorter gives the required acyclic boundary. For $k=1$, the
six-gate replacement in CoreReuse.lean gives the bound of three.
An internal column's three ranks generally depend on higher bits, so
its own raw bits do not supply this prefix-sorter replacement.

## Consequence for tight survivors

AstraTight.lean gives injective survival outside the singleton kill class.
Under the tight lower-bound hypothesis, CoreReuse.lean also gives optimality
of the compact zero sorter. An active surviving class whose compact
zero image is a non-output class can be charged to an exchange only if it is
unretained in the applicable trace. For $A$ distinct such classes,
at least $\max(0,A-3k)$ must have a path to an unselected output avoiding
the selected nodes in the joint one-rank exchange. For the prefix-triple
exchange use $\mathrm{OPT}(3,k)-3k$ in place of $3k$.
These are conditions on the chosen derivation of the compact family.
Dependence on the deleted top bit in the original family supplies no
such path localization by itself. In particular the active-survivor count
alone does not show that enough classes can be discarded, and the joint
bound does not exclude an optimal tight family in which active gates
feed many outputs.
