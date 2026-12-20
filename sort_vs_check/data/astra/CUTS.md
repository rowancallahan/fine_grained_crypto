# How much can two cuts share?

Paper argument for the tagged restriction in TagReduction.lean. No routing or network coding conjecture is needed.

## Counting with free information

On a finite nonempty row set R suppose output O is determined by binary wires C and side information F. In each fibre F=f, distinct O tuples require distinct C tuples. Thus

    |C| ≥ ceil(log₂ max_f |O(R_f)|).

If F has at most 2^d values this also gives |C| ≥ ceil(log₂ |O(R)|) − d. Count signed copies only once. Include bypassing raw input wires or charge them as side information.

For outputs A and B decoded from cuts X and Y, with common F, fix one fibre and let a,b,p count distinct A, B and joint tuples there. Put s_X = |X| − log₂ a and s_Y = |Y| − log₂ b. Apply the lemma to X ∪ Y and rearrange to obtain

    |X ∩ Y| ≤ s_X + s_Y + log₂(ab/p).

For different free inputs, condition on BOTH before counting. On a product of output sets, p=ab, so only excess width pays for overlap. In particular two exact power-of-two cuts cannot share even one wire. This holds for arbitrary coded wires. For a uniform distribution on the product, an individual shared wire D also satisfies H(D) ≤ s_X+s_Y by H(X)+H(Y) ≥ H(X,Y)+H(D).

## Tagged three-key sorter

Write q=2^w. A is the sorted sequence of key values and B the sequence of original indices in stable sorted order. Together they recover all inputs, even with ties. With no side information p=q³, so

    |X ∩ Y| ≤ |X| + |Y| − 3w.

At fixed identity order the move cut must distinguish binomial(q+2,3) sorted sequences. At fixed distinct sorted values the tag cut must distinguish six permutations (w ≥ 2), hence needs ≥3 bits. On all distinct rows the two outputs form a product of size 6·binomial(q,3). For w ≥ 4 this exceeds 2^(3w−1), so even on these rows the union needs 3w wires. These are conditional information requirements. A wire counted in one need not be dedicated to that job.

For any k columns below the two most significant bits, choose sorted prefixes 00,01,10, set other unselected bits to zero, vary all 3k selected bits and permute the three words arbitrarily. The selected sorted bits and order form a product of size 2^(3k)·6. Cuts decoding these two outputs without bypasses need ≥3k and ≥3 wires, with union ≥3k+3. Thus even one column with a three-wire value cut and a three-wire tag cut forces disjointness. Charging prefixes as free inputs would give the order away and invalidate the second count.

## Two comparisons with a common query

Suppose X(a,c) and Y(a,c) are messages computed independently of b, from which separate decoders given b recover [a≤b] and [b≤c] for every b. The vector of answers over all b determines a and c respectively by the first and last true positions. Apply the product bound to these answer vectors. Each message needs w bits and overlap is at most |X|+|Y|−2w. The same reasoning applies to an actual circuit cut before b enters if no a,c information bypasses it. A cut after b enters need not encode an entire answer vector.

## Limits

Neither cut size nor cut intersection counts all gates in a cone. For independent bits u,v the cuts {u XOR v,v} and {u XOR v,u} decode u and v and share a wire individually independent of each output. Complementary side information makes it useful. No unconditional cone cap follows without a structural argument controlling excess width and how often wires are charged. Distinct keys are an available restriction when q ≥ n, not a promise on arbitrary inputs. A coding advantage in other networks alone supplies neither a faster sorting circuit nor a separation.
