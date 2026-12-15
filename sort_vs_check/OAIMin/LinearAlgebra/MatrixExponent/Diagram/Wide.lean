import OAIMin.LinearAlgebra.MatrixExponent.FunctionNetwork
import OAIMin.LinearAlgebra.MatrixExponent.Network

section
/-!
# Tensor powers on independent bit bundles

Products, concatenation and regrouping are witnessed by structural
permutations of the exterior positions. No gates identify or discard bits.
-/

namespace OAI.LinearAlgebra.MatrixExponent

abbrev copies (a : Wire) : ℕ → Wire
  | 0 => .unit
  | d + 1 => .pair a (copies a d)

@[simp] theorem wd_copies (a : Wire) (d : ℕ) : wd (copies a d) = d * wd a := by
  induction d with
  | zero => simp [wd]
  | succ d ih => simp [wd, ih, Nat.succ_mul, Nat.add_comm]

def unitCopies : (d : ℕ) → Val (copies .unit d)
  | 0 => ()
  | d + 1 => ((), unitCopies d)

theorem Rewire.unitCopies (d : ℕ) : Rewire .unit (copies .unit d) (fun _ => MatrixExponent.unitCopies d) := by
  induction d with
  | zero => exact .id .unit
  | succ d ih => exact (Rewire.unit' .unit).comp ((Rewire.id .unit).par ih)

theorem Rewire.copiesUnit (d : ℕ) : Rewire (copies .unit d) .unit (fun _ => ()) := by
  obtain ⟨_, h, _⟩ := (unitCopies d).inverse
  exact h

theorem eq_unitCopies (d : ℕ) (x : Val (copies .unit d)) : x = unitCopies d := by
  induction d with
  | zero => rfl
  | succ d ih => exact Prod.ext rfl (ih x.2)

variable {F : Type}
variable [Field F]
variable {a b c d : Wire}

/-- Transport a network along permutations in the forward direction. -/
theorem Net.rewire {k : Val a → Val b → F} {l : Val c → Val d → F}
    {f : Val a → Val c} {g : Val b → Val d} {m : ℕ}
    (h : Net F a b k m) (hf : Rewire a c f) (hg : Rewire b d g)
    (he : ∀ x y, l (f x) (g y) = k x y) : Net F c d l m := by
  obtain ⟨f', hf', ef⟩ := hf.inverse
  obtain ⟨g', hg', eg⟩ := hg.inverse
  have hl : l = fun x y => k (f' x) (g' y) := by
    funext x y
    rw [← he, (ef _ x).mpr rfl, (eg _ y).mpr rfl]
  rw [hl]
  exact (h.pre hf').post hg'

def power (k : Val a → Val b → F) : (d : ℕ) → Val (copies a d) → Val (copies b d) → F
  | 0, _, _ => 1
  | d + 1, x, y => k x.1 y.1 * power k d x.2 y.2

theorem Net.power {k : Val a → Val b → F} {m : ℕ} (h : Net F a b k m) (d : ℕ) :
    Net F (copies a d) (copies b d) (MatrixExponent.power k d) (d * m) := by
  induction d with
  | zero => rw [Nat.zero_mul]; exact .empty
  | succ d ih => rw [Nat.succ_mul, Nat.add_comm (d * m) m]; exact h.par ih

def zipCopies (a b : Wire) :
    (t : ℕ) → Val (.pair (copies a t) (copies b t)) → Val (copies (.pair a b) t)
  | 0, _ => ()
  | t + 1, x => ((x.1.1, x.2.1), zipCopies a b t (x.1.2, x.2.2))

theorem Rewire.zipCopies (a b : Wire) (t : ℕ) :
    Rewire (.pair (copies a t) (copies b t)) (copies (.pair a b) t) (MatrixExponent.zipCopies a b t) := by
  induction t with
  | zero => exact .unit .unit
  | succ t ih =>
    exact (Rewire.middle a _ b _).comp ((Rewire.id (.pair a b)).par ih)

theorem power_zip (k : Val a → Val b → F) (l : Val c → Val d → F) (t : ℕ)
    (x : Val (.pair (copies a t) (copies c t))) (y : Val (.pair (copies b t) (copies d t))) :
    power (fun (s : Val (.pair a c)) (u : Val (.pair b d)) => k s.1 u.1 * l s.2 u.2) t
      (zipCopies a c t x) (zipCopies b d t y) = power k t x.1 y.1 * power l t x.2 y.2 := by
  induction t with
  | zero => simp [power]
  | succ t ih =>
    simp only [power, zipCopies, ih]
    exact mul_mul_mul_comm _ _ _ _

/-- The first block has length m. Writing the sum as n+m exposes Lean's
recursion on the first block without casts. -/
def appendCopies (a : Wire) :
    (m n : ℕ) → Val (.pair (copies a m) (copies a n)) → Val (copies a (n + m))
  | 0, _, x => x.2
  | m + 1, n, x => (x.1.1, appendCopies a m n (x.1.2, x.2))

theorem Rewire.appendCopies (a : Wire) (m n : ℕ) :
    Rewire (.pair (copies a m) (copies a n)) (copies a (n + m)) (MatrixExponent.appendCopies a m n) := by
  induction m with
  | zero => exact (Rewire.swap .unit _).comp (.unit _)
  | succ m ih => exact (Rewire.assoc a _ _).comp ((Rewire.id a).par ih)

theorem power_append (k : Val a → Val b → F) (m n : ℕ)
    (x : Val (.pair (copies a m) (copies a n))) (y : Val (.pair (copies b m) (copies b n))) :
    power k (n + m) (appendCopies a m n x) (appendCopies b m n y) =
      power k m x.1 y.1 * power k n x.2 y.2 := by
  induction m with
  | zero => simp [appendCopies, power]
  | succ m ih =>
    change k x.1.1 y.1.1 * power k (n + m) (appendCopies a m n _) (appendCopies b m n _) = _
    rw [ih]
    exact (mul_assoc _ _ _).symm

def joinCopies (a : Wire) (d : ℕ) :
    (t : ℕ) → Val (copies (copies a d) t) → Val (copies a (d * t))
  | 0, _ => ()
  | t + 1, x => appendCopies a d (d * t) (x.1, joinCopies a d t x.2)

theorem Rewire.joinCopies (a : Wire) (d t : ℕ) :
    Rewire (copies (copies a d) t) (copies a (d * t)) (MatrixExponent.joinCopies a d t) := by
  induction t with
  | zero => exact .id .unit
  | succ t ih => exact ((Rewire.id _).par ih).comp (appendCopies a d (d * t))

theorem power_join (k : Val a → Val b → F) (d t : ℕ)
    (x : Val (copies (copies a d) t)) (y : Val (copies (copies b d) t)) :
    power k (d * t) (joinCopies a d t x) (joinCopies b d t y) = power (power k d) t x y := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change power k (d * t + d) (appendCopies a d (d * t) _) (appendCopies b d (d * t) _) = _
    rw [power_append, ih]
    rfl

def mapCopies (f : Val a → Val b) : (t : ℕ) → Val (copies a t) → Val (copies b t)
  | 0, _ => ()
  | t + 1, x => (f x.1, mapCopies f t x.2)

theorem Rewire.mapCopies {f : Val a → Val b} (h : Rewire a b f) (t : ℕ) :
    Rewire (copies a t) (copies b t) (MatrixExponent.mapCopies f t) := by
  induction t with
  | zero => exact .id .unit
  | succ t ih => exact h.par ih

theorem power_map {f : Val a → Val c} {g : Val b → Val d}
    {k : Val a → Val b → F} {l : Val c → Val d → F}
    (he : ∀ x y, l (f x) (g y) = k x y) (t : ℕ) (x : Val (copies a t)) (y : Val (copies b t)) :
    power l t (mapCopies f t x) (mapCopies g t y) = power k t x y := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [power, mapCopies, he, ih]

def listCopies (w : ℕ) :
    (t : ℕ) → Val (lists w t) → Val (copies (tree w (word (2 * w))) t)
  | 0, _ => ()
  | t + 1, x => (x.1, listCopies w t x.2)

theorem Rewire.listCopies (w t : ℕ) :
    Rewire (lists w t) (copies (tree w (word (2 * w))) t) (MatrixExponent.listCopies w t) := by
  induction t with
  | zero => exact .id .unit
  | succ t ih => exact (Rewire.id _).par ih

theorem power_distinct (F : Type) [Field F] (w t : ℕ) (x : Val (lists w t))
    (y : Val (copies .unit t)) :
    power (fun (z : Val (tree w (word (2 * w)))) (_ : Val .unit) =>
      if (flatten w z).Nodup then (1 : F) else 0) t (listCopies w t x) y =
        distinctPower F w t x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [power, listCopies, distinctPower, ih]
    rfl

end OAI.LinearAlgebra.MatrixExponent
end

section
/-!
# Networks of arbitrary arity

The cost of a station is one plus its arity. A predicate on tables
tracks allowed labels. Joins and reordering expose no new positions.
-/

namespace OAI.LinearAlgebra.MatrixExponent

section
variable {F K : Type}
variable [Field F]
variable [Field K]
variable {a b : Wire}
variable {k : Val a → Val b → F}
variable {m : ℕ}

theorem Rewire.width {f : Val a → Val b} (h : Rewire a b f) : wd a = wd b := by
  induction h <;> simp_all only [wd] <;> omega

end

abbrev Table (K : Type) := Σ a b : Wire, Val a → Val b → K

inductive Wide (K : Type) [Field K] (u : ℕ) (labels : Set (Table K)) :
    (a b : Wire) → (Val a → Val b → K) → ℕ → Prop
  | empty : Wide K u labels .unit .unit (fun _ _ => 1) 0
  | table (a b) (k : Val a → Val b → K) (arity : wd a + wd b ≤ u)
      (label : wd a + wd b ≤ 3 ∨ ⟨a, b, k⟩ ∈ labels) :
      Wide K u labels a b k (1 + (wd a + wd b))
  | par {a b c d k l m n} : Wide K u labels a b k m → Wide K u labels c d l n →
      Wide K u labels (.pair a c) (.pair b d) (fun x y => k x.1 y.1 * l x.2 y.2) (m + n)
  | comp {a b c k l m n} : Wide K u labels a b k m → Wide K u labels b c l n →
      Wide K u labels a c (fun x z => ∑ y : Val b, k x y * l y z) (m + n)
  | trace {a b c k m} : Wide K u labels (.pair a c) (.pair b c) k m →
      Wide K u labels a b (fun x y => ∑ z : Val c, k (x, z) (y, z)) m
  | pre {a b c f k m} : Wide K u labels b c k m → Rewire a b f →
      Wide K u labels a c (fun x y => k (f x) y) m
  | post {a b c f k m} : Wide K u labels a b k m → Rewire c b f →
      Wide K u labels a c (fun x y => k x (f y)) m

variable {F : Type}
variable [Field F]
variable {a b : Wire}
variable {k : Val a → Val b → F}
variable {m : ℕ}

theorem Wide.width {u : ℕ} {L : Set (Table F)} (h : Wide F u L a b k m) :
    wd a + wd b ≤ m := by
  induction h with
  | empty => simp [wd]
  | table => omega
  | par _ _ ih ig => simp only [wd]; omega
  | comp _ _ ih ig => omega
  | trace _ ih => simp only [wd] at ih; omega
  | pre _ hf ih => rwa [hf.width]
  | post _ hf ih => rwa [hf.width]

theorem Net.wide (h : Net F a b k m) : ∃ s ≤ 4 * m, Wide F 3 ∅ a b k s := by
  induction h with
  | empty => exact ⟨_, le_rfl, .empty⟩
  | table _ _ _ ht => exact ⟨_, by omega, .table _ _ _ ht (.inl ht)⟩
  | par _ _ ih ig =>
    obtain ⟨s, hs, h⟩ := ih
    obtain ⟨t, ht, g⟩ := ig
    exact ⟨_, by omega, h.par g⟩
  | comp _ _ ih ig =>
    obtain ⟨s, hs, h⟩ := ih
    obtain ⟨t, ht, g⟩ := ig
    exact ⟨_, by omega, h.comp g⟩
  | trace _ ih =>
    obtain ⟨s, hs, h⟩ := ih
    exact ⟨s, hs, h.trace⟩
  | pre _ hr ih =>
    obtain ⟨s, hs, h⟩ := ih
    exact ⟨s, hs, h.pre hr⟩
  | post _ hr ih =>
    obtain ⟨s, hs, h⟩ := ih
    exact ⟨s, hs, h.post hr⟩

end OAI.LinearAlgebra.MatrixExponent
end
