"""strat1_gadget: a reader-only unmasking of the two-key top outputs: A = e1 & e2, e_i inactive OR-type readers.  Z(0,1)-constant, no extra death forced by the Lemma-O closure."""
import itertools
ok = True
for x1, x2, h in itertools.product((0, 1), repeat=3):
    r1 = x1 | ((1 - x2) & h); r2 = x2 | ((1 - x1) & (1 - h))
    ok &= (r1 & r2) == (x1 & x2)
print('A = (x1 | (~x2 & h)) & (x2 | (~x1 & ~h)) equals x1&x2 for all h:', ok)
# images: on Q0 (x=0): r1=h, r2=~h ; on Q1 (x=1): r1=r2=1
