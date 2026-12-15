import OAIMin.LinearAlgebra.MatrixExponent.Lookup.Counter
import OAIMin.LinearAlgebra.MatrixExponent.Lookup.Scan
import OAIMin.LinearAlgebra.MatrixExponent.Diagram.Wide

section
/-! # Uniqueness of the guessed multiplicities and their product -/

namespace OAI.LinearAlgebra.MatrixExponent.Lookup

variable {F : Type}
variable [Field F]

def expected (a : Wire) (xs : List (Val a)) :
    (l : ℕ) → Val (tree l a) → Val (tree l (count a))
  | 0, z => bits _ (xs.count z)
  | l + 1, z => (expected a xs l z.1, expected a xs l z.2)

def weight (a : Wire) (f : Val a → F) :
    (l : ℕ) → Val (tree l a) → Val (tree l (count a)) → F
  | 0, z, c => f z ^ value _ c
  | l + 1, z, c => weight a f l z.1 c.1 * weight a f l z.2 c.2

private theorem fold_queries (a : Wire) (z : Val a) (ok : Bool) (k : ℕ) :
    (List.replicate k (query a z)).foldl (step a) (ok, zero _) = (ok, bits _ k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ', List.foldl_append, ih]
    simp [step, query, bits, Function.iterate_succ_apply']

theorem fold_dict (a : Wire) (xs : List (Val a)) (l : ℕ)
    (z : Val (tree l a)) (c : Val (tree l (count a))) (ok : Bool) :
    ((flatten l (dict a l z c)).flatMap (group a xs)).foldl (step a) (ok, zero _) =
      (ok && decide (expected a xs l z = c), zero _) := by
  induction l generalizing ok with
  | zero =>
    simp only [flatten, dict, List.flatMap_singleton, group, List.foldl_append]
    rw [fold_queries a z ok]
    rfl
  | succ l ih =>
    simp only [flatten, dict, List.flatMap_append, List.foldl_append, ih, expected]
    simp [Prod.ext_iff, Bool.and_assoc]

private theorem product_counts (a : Wire) (xs zs : List (Val a)) (f : Val a → F)
    (hn : zs.Nodup) (hall : ∀ z, z ∈ zs) :
    (zs.map fun z => f z ^ xs.count z).prod = (xs.map f).prod := by
  rw [← List.prod_toFinset _ hn, Finset.prod_list_map_count xs f]
  symm
  apply Finset.prod_subset
  · exact fun i _ => List.mem_toFinset.mpr (hall i)
  · intro i _ hi
    rw [List.count_eq_zero_of_not_mem (mt List.mem_toFinset.mpr hi), pow_zero]

private theorem weight_expected (a : Wire) (f : Val a → F) (xs : List (Val a))
    (hxs : xs.length < 2 ^ (wd a + 1)) (l : ℕ) (z : Val (tree l a)) :
    weight a f l z (expected a xs l z) = ((flatten l z).map fun x => f x ^ xs.count x).prod := by
  induction l with
  | zero =>
    simp only [weight, expected, flatten, List.map_singleton, List.prod_singleton]
    rw [value_bits (List.count_le_length.trans_lt hxs)]
  | succ l ih =>
    simp only [weight, expected, flatten, List.map_append, List.prod_append, ih]

theorem weight_lookup (a : Wire) (f : Val a → F) (x z : Val (tree (wd a) a))
    (hn : (flatten (wd a) z).Nodup) (hall : ∀ y : Val a, y ∈ flatten (wd a) z) :
    weight a f (wd a) z (expected a (flatten (wd a) x) (wd a) z) =
      ((flatten (wd a) x).map f).prod := by
  have len (l : ℕ) (x : Val (tree l a)) : (flatten l x).length = 2 ^ l := by
    induction l with
    | zero => rfl
    | succ l ih => simp [flatten, ih, pow_succ, mul_two]
  have hxs : (flatten (wd a) x).length < 2 ^ (wd a + 1) := by
    rw [len, pow_succ]
    have := pow_pos (by decide : 0 < 2) (wd a)
    omega
  rw [weight_expected a f _ hxs, product_counts _ _ _ _ hn hall]

end OAI.LinearAlgebra.MatrixExponent.Lookup
end

section
/-!
# Simultaneous evaluation at all query positions

One sorting call handles query rows and a fixed dictionary carrying
guessed counts. The trace contracts the count wires with binary weights.
Exactly one assignment passes the scan, including in positive characteristic.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Lookup

variable (K : Type)
variable [Field K]
variable (a : Wire)

theorem queries_net (l : ℕ) :
    DNet K (tree l a) (tree l (row a)) (queries a l) (2 ^ l * wd (row a)) := by
  induction l with
  | zero =>
    rw [pow_zero, one_mul]
    exact ((DNet.id K a).par (const_net K (state a) (false, zero _))).pre (.unit' _)
  | succ l ih =>
    rw [pow_succ, mul_two, add_mul]
    exact ih.par ih

theorem dict_net (l : ℕ) (z : Val (tree l a)) :
    DNet K (tree l (count a)) (tree l (row a)) (dict a l z) (2 ^ l * wd (row a)) := by
  induction l with
  | zero =>
    rw [pow_zero, one_mul]
    have payload := ((const_net K .bit true).par (DNet.id K (count a))).pre
      ((Rewire.unit' _).comp (.swap _ _))
    exact ((const_net K a z).par payload).pre ((Rewire.unit' _).comp (.swap _ _))
  | succ l ih =>
    rw [pow_succ, mul_two, add_mul]
    exact (ih z.1).par (ih z.2)

theorem weights_net (f : Val a → K) (l : ℕ) (z : Val (tree l a)) :
    Net K .unit (tree l (count a)) (fun _ y => weight a f l z y) (2 ^ l * (wd a + 1)) := by
  induction l with
  | zero =>
    rw [pow_zero, one_mul]
    exact weight_net K _ (f z)
  | succ l ih =>
    rw [pow_succ, mul_two, add_mul]
    exact ((ih z.1).par (ih z.2)).pre (.unit' .unit)

end OAI.LinearAlgebra.MatrixExponent.Lookup
end
