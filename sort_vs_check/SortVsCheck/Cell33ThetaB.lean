module

public import SortVsCheck.Cell33ThetaA

/-!
# Cell `(3,3)` THETA, part B: contexts, tops, the three top outputs
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

namespace Theta
open BlockZero

/-- A bare derivation (see `Der`). -/
structure Cx (m : ℕ) where
  n : ℕ
  g : ℕ → BF m
  op : ℕ → Bool → Bool → Bool
  U : ℕ → BF m
  V : ℕ → BF m
  gate : ∀ i < n, g i = fun z => op i (U i z) (V i z)
  wU : ∀ i < n, Triv (U i) ∨ ∃ j < i, U i = g j
  wV : ∀ i < n, Triv (V i) ∨ ∃ j < i, V i = g j
  nt : ∀ i < n, ¬Triv (g i)
  z0 : ∀ i < n, g i (fun _ => false) = false
  inj : ∀ i < n, ∀ j < n, g i = g j → i = j

/-- A derivation together with the three tops and the indices of the three top outputs. -/
structure Tc (m : ℕ) extends Cx m where
  Tt : Finset (Fin m)
  hT : Tt.card = 3
  iA : ℕ
  iM : ℕ
  iO : ℕ
  hiA : iA < n ∧ g iA = thrOn Tt 3
  hiM : iM < n ∧ g iM = thrOn Tt 2
  hiO : iO < n ∧ g iO = thrOn Tt 1

def lit {m : ℕ} (p : Fin m) (b : Bool) : BF m := fun z => xor b (z p)

theorem triv_lit {m : ℕ} (p : Fin m) (b : Bool) : Triv (lit p b) := Or.inr ⟨p, b, rfl⟩

/-- Set all tops to `c`. -/
def Zc {m : ℕ} (Tt : Finset (Fin m)) (c : Bool) (z : Fin m → Bool) : Fin m → Bool :=
  fun p => if p ∈ Tt then c else z p

theorem Zc_atom {m : ℕ} (Tt : Finset (Fin m)) (c : Bool) (p : Fin m) :
    Atom (fun z => Zc Tt c z p) := by
  by_cases h : p ∈ Tt
  · exact Or.inl ⟨c, by funext z; simp [Zc, h]⟩
  · exact Or.inr ⟨p, by funext z; simp [Zc, h]⟩

/-- Constant on the subcube `Q_c` where all tops equal `c`. -/
def ConstOn {m : ℕ} (Tt : Finset (Fin m)) (c : Bool) (f : BF m) : Prop :=
  ∃ k, ∀ z, f (Zc Tt c z) = k

theorem triv_of_constOn {m : ℕ} {Tt : Finset (Fin m)} {c : Bool} {f : BF m}
    (h : ConstOn Tt c f) : Triv (precomp (Zc Tt c) f) := by
  obtain ⟨k, hk⟩ := h
  exact Or.inl ⟨k, funext hk⟩

theorem not_constOn_lit {m : ℕ} {Tt : Finset (Fin m)} {c : Bool} {p : Fin m} (hp : p ∉ Tt)
    (b : Bool) : ¬ConstOn Tt c (lit p b) := by
  rintro ⟨k, hk⟩
  have h1 := hk (fun _ => false)
  have h2 := hk (fun _ => true)
  simp [lit, Zc, hp] at h1 h2
  rw [← h1] at h2
  cases b <;> simp at h2

theorem indep_lit {m : ℕ} {p s : Fin m} (h : p ≠ s) (b : Bool) : IndepOf s (lit p b) := by
  intro z c
  simp [lit, upd_ne h]

theorem triv_indep_or_lit {m : ℕ} {s : Fin m} {w : BF m} (hT : Triv w) :
    IndepOf s w ∨ ∃ b, w = lit s b := by
  rcases hT with ⟨k, rfl⟩ | ⟨p, b, rfl⟩
  · exact Or.inl fun _ _ => rfl
  · by_cases h : p = s
    · subst h; exact Or.inr ⟨b, rfl⟩
    · exact Or.inl (indep_lit h b)

theorem indep_gate {m : ℕ} {s : Fin m} (op : Bool → Bool → Bool) {u v : BF m}
    (hu : IndepOf s u) (hv : IndepOf s v) : IndepOf s (fun z => op (u z) (v z)) :=
  indepOf_op op u v hu hv

/-! ### Readers -/

section
variable {m : ℕ} (C : Cx m)

/-- Index `i` reads the literal `±s`. -/
def Rd (s : Fin m) (i : ℕ) : Prop := i < C.n ∧ ∃ b, C.U i = lit s b ∨ C.V i = lit s b

/-- `f` is the first index whose function depends on `s`. -/
def FirstDep (s : Fin m) (f : ℕ) : Prop :=
  f < C.n ∧ ¬IndepOf s (C.g f) ∧ ∀ j < f, IndepOf s (C.g j)

theorem first_form {s : Fin m} {f : ℕ} (hf : FirstDep C s f) :
    ∃ b, (C.U f = lit s b ∧ IndepOf s (C.V f)) ∨ (C.V f = lit s b ∧ IndepOf s (C.U f)) := by
  obtain ⟨hfn, hd, hmin⟩ := hf
  have wire : ∀ W : BF m, (Triv W ∨ ∃ j < f, W = C.g j) → IndepOf s W ∨ ∃ b, W = lit s b := by
    intro W hW
    rcases hW with h | ⟨j, hj, rfl⟩
    · exact triv_indep_or_lit h
    · exact Or.inl (hmin j hj)
  have hg := C.gate f hfn
  rcases wire _ (C.wU f hfn) with hu | ⟨b, hb⟩ <;> rcases wire _ (C.wV f hfn) with hv | ⟨b', hb'⟩
  · exact absurd (by rw [hg]; exact indep_gate _ hu hv) hd
  · exact ⟨b', Or.inr ⟨hb', hu⟩⟩
  · exact ⟨b, Or.inl ⟨hb, hv⟩⟩
  · exfalso
    apply C.nt f hfn
    have : C.g f = fun y => (fun x : Bool => C.op f (xor b x) (xor b' x)) (y s) := by
      rw [hg]; funext y; simp [hb, hb', lit]
    rw [this]
    exact triv_comp (fun x : Bool => C.op f (xor b x) (xor b' x)) (triv_proj s)

theorem nn_of_constU {e : (Fin m → Bool) → (Fin m → Bool)} (he : ∀ p, Atom (fun y => e y p))
    {i : ℕ} (hi : i < C.n) {k : Bool} (hk : precomp e (C.U i) = fun _ => k) :
    NonNew C.g e i := by
  have eq : precomp e (C.g i) = fun y => C.op i k (precomp e (C.V i) y) := by
    funext y
    rw [C.gate i hi]
    have := congrFun hk y
    simp only [precomp] at this ⊢
    rw [this]
  rcases C.wV i hi with hT | ⟨j, hj, hj'⟩
  · left; rw [eq]; exact triv_comp _ (triv_cmp e he hT)
  · rw [hj'] at eq
    rcases comp_bool (C.op i k) (precomp e (C.g j)) with h | h
    · left; rw [eq]; exact Or.inl h
    · by_cases hT : Triv (precomp e (C.g j))
      · left; rw [eq]; exact (triv_congr h).2 hT
      · right; exact ⟨j, hj, hT, by rw [eq]; exact h.symm⟩

theorem nn_of_constV {e : (Fin m → Bool) → (Fin m → Bool)} (he : ∀ p, Atom (fun y => e y p))
    {i : ℕ} (hi : i < C.n) {k : Bool} (hk : precomp e (C.V i) = fun _ => k) :
    NonNew C.g e i := by
  have eq : precomp e (C.g i) = fun y => C.op i (precomp e (C.U i) y) k := by
    funext y
    rw [C.gate i hi]
    have := congrFun hk y
    simp only [precomp] at this ⊢
    rw [this]
  rcases C.wU i hi with hT | ⟨j, hj, hj'⟩
  · left; rw [eq]; exact triv_comp (fun a => C.op i a k) (triv_cmp e he hT)
  · rw [hj'] at eq
    rcases comp_bool (fun a => C.op i a k) (precomp e (C.g j)) with h | h
    · left; rw [eq]; exact Or.inl h
    · by_cases hT : Triv (precomp e (C.g j))
      · left; rw [eq]; exact (triv_congr h).2 hT
      · right; exact ⟨j, hj, hT, by rw [eq]; exact h.symm⟩

theorem nn_of_rd {e : (Fin m → Bool) → (Fin m → Bool)} (he : ∀ p, Atom (fun y => e y p))
    {s : Fin m} {c : Bool} (hs : ∀ z, e z s = c) {i : ℕ} (h : Rd C s i) : NonNew C.g e i := by
  obtain ⟨hi, b, hb | hb⟩ := h
  · refine nn_of_constU C he hi (k := xor b c) ?_
    rw [hb]; funext z; simp [precomp, lit, hs]
  · refine nn_of_constV C he hi (k := xor b c) ?_
    rw [hb]; funext z; simp [precomp, lit, hs]

end

end Theta
end SortVsCheck
