module

public import Cslib.Computability.Circuit.Full
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Set

/-!
# Computing all thresholds needs `2n - 2` gates

Any fan-in-2 circuit (over any basis) whose outputs include all `n` threshold functions of
`n` bits has at least `2n - 2` gates. The proof is semantic gate counting: restricting the
last variable to a suitable constant kills at least two classes (up to complement) of
non-trivial gate functions.
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits

open scoped Classical

/-- Boolean functions of `n` bits. -/
abbrev BF (n : ℕ) := (Fin n → Bool) → Bool

/-- number of true inputs -/
def weight {n : ℕ} (x : Fin n → Bool) : ℕ := (Finset.univ.filter fun i => x i = true).card

/-- The `k`-th threshold function of `n` bits. -/
def thr (n k : ℕ) : BF n := fun x => decide (k ≤ weight x)

/-- Normal form of a function up to complement: the representative that is `false` at zero. -/
def norm {n : ℕ} (f : BF n) : BF n := if f (fun _ => false) then (fun x => !f x) else f

/-- Constants and projections: functions available for free. -/
def Atom {n : ℕ} (f : BF n) : Prop := (∃ b, f = fun _ => b) ∨ ∃ i, f = fun x => x i

/-- Constants, projections and negated projections. -/
def Triv {n : ℕ} (f : BF n) : Prop :=
  (∃ b, f = fun _ => b) ∨ ∃ i b, f = fun x => xor b (x i)

theorem atom_triv {n : ℕ} {f : BF n} (h : Atom f) : Triv f := by
  rcases h with h | ⟨i, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨i, false, by funext x; simp⟩

theorem triv_not {n : ℕ} {f : BF n} (h : Triv f) : Triv (fun x => !f x) := by
  rcases h with ⟨b, rfl⟩ | ⟨i, b, rfl⟩
  · exact Or.inl ⟨!b, rfl⟩
  · exact Or.inr ⟨i, !b, by funext x; cases b <;> simp⟩

theorem triv_not_iff {n : ℕ} {f : BF n} : Triv (fun x => !f x) ↔ Triv f := by
  refine ⟨fun h => ?_, triv_not⟩
  have := triv_not h
  simpa using this

theorem norm_cases {n : ℕ} (f : BF n) : norm f = f ∨ norm f = fun x => !f x := by
  unfold norm; split_ifs <;> simp

theorem norm_not {n : ℕ} (f : BF n) : norm (fun x => !f x) = norm f := by
  unfold norm
  cases h : f (fun _ => false) <;> simp [h]

theorem norm_eq_cases {n : ℕ} {f g : BF n} (h : norm f = norm g) :
    f = g ∨ f = fun x => !g x := by
  rcases norm_cases f with hf | hf <;> rcases norm_cases g with hg | hg <;>
    rw [hf, hg] at h
  · exact Or.inl h
  · exact Or.inr h
  · right; funext x; have := congrFun h x; rw [← this]; simp
  · left; funext x; have := congrFun h x; simpa using this

theorem triv_norm {n : ℕ} {f : BF n} : Triv (norm f) ↔ Triv f := by
  rcases norm_cases f with h | h <;> rw [h]
  exact triv_not_iff

theorem triv_congr {n : ℕ} {f g : BF n} (h : norm f = norm g) : Triv f ↔ Triv g := by
  rw [← triv_norm, h, triv_norm]

/-! ### Restricting the last variable -/

/-- Append a last bit. -/
def snocB {n : ℕ} (y : Fin n → Bool) (c : Bool) : Fin (n + 1) → Bool :=
  Fin.snoc (α := fun _ => Bool) y c

@[simp] theorem snocB_last {n : ℕ} (y : Fin n → Bool) (c : Bool) :
    snocB y c (Fin.last n) = c := by simp [snocB]

@[simp] theorem snocB_castSucc {n : ℕ} (y : Fin n → Bool) (c : Bool) (i : Fin n) :
    snocB y c i.castSucc = y i := by simp [snocB]

theorem snocB_init {n : ℕ} (x : Fin (n + 1) → Bool) :
    snocB (fun i => x i.castSucc) (x (Fin.last n)) = x := by
  funext i
  cases i using Fin.lastCases <;> simp

/-- Restrict the last variable to `c`. -/
def r {n : ℕ} (c : Bool) (f : BF (n + 1)) : BF n := fun y => f (snocB y c)

/-- `f` does not depend on the last variable. -/
def Indep {n : ℕ} (f : BF (n + 1)) : Prop := ∀ y, f (snocB y true) = f (snocB y false)

/-- `f` depends on the last variable only. -/
def OnlyLast {n : ℕ} (f : BF (n + 1)) : Prop := ∀ c, ∃ b, r c f = fun _ => b

theorem norm_r_norm {n : ℕ} (c : Bool) (f : BF (n + 1)) : norm (r c (norm f)) = norm (r c f) := by
  rcases norm_cases f with h | h <;> rw [h]
  exact norm_not (r c f)

theorem rho_congr {n : ℕ} (c : Bool) {f g : BF (n + 1)} (h : norm f = norm g) :
    norm (r c f) = norm (r c g) := by
  rw [← norm_r_norm, h, norm_r_norm]

theorem triv_r {n : ℕ} (c : Bool) {f : BF (n + 1)} (h : Triv f) : Triv (r c f) := by
  rcases h with ⟨b, rfl⟩ | ⟨i, b, rfl⟩
  · exact Or.inl ⟨b, rfl⟩
  · cases i using Fin.lastCases with
    | last => exact Or.inl ⟨xor b c, by funext y; simp [r]⟩
    | cast j => exact Or.inr ⟨j, b, by funext y; simp [r]⟩

theorem atom_r {n : ℕ} (c : Bool) {f : BF (n + 1)} (h : Atom f) : Atom (r c f) := by
  rcases h with ⟨b, rfl⟩ | ⟨i, rfl⟩
  · exact Or.inl ⟨b, rfl⟩
  · cases i using Fin.lastCases with
    | last => exact Or.inl ⟨c, by funext y; simp [r]⟩
    | cast j => exact Or.inr ⟨j, by funext y; simp [r]⟩

theorem indep_congr {n : ℕ} {f g : BF (n + 1)} (h : norm f = norm g) : Indep f ↔ Indep g := by
  rcases norm_eq_cases h with rfl | rfl
  · rfl
  · simp [Indep]

theorem onlyLast_triv {n : ℕ} {f : BF (n + 1)} (h : OnlyLast f) : Triv f := by
  obtain ⟨b0, h0⟩ := h false
  obtain ⟨b1, h1⟩ := h true
  have key : ∀ x, f x = cond (x (Fin.last n)) b1 b0 := by
    intro x
    have e := snocB_init x
    cases hx : x (Fin.last n)
    · rw [hx] at e; rw [← e]; exact congrFun h0 _
    · rw [hx] at e; rw [← e]; exact congrFun h1 _
  by_cases hb : b0 = b1
  · subst hb
    exact Or.inl ⟨b0, by funext x; rw [key]; cases x (Fin.last n) <;> rfl⟩
  · refine Or.inr ⟨Fin.last n, b0, ?_⟩
    funext x
    rw [key]
    cases x (Fin.last n) <;> cases b0 <;> cases b1 <;> simp_all

theorem triv_cases_last {n : ℕ} {f : BF (n + 1)} (h : Triv f) : Indep f ∨ OnlyLast f := by
  rcases h with ⟨b, rfl⟩ | ⟨i, b, rfl⟩
  · exact Or.inl fun _ => rfl
  · cases i using Fin.lastCases with
    | last => exact Or.inr fun c => ⟨xor b c, by funext y; simp [r]⟩
    | cast j => exact Or.inl fun y => by simp

theorem comp_bool {n : ℕ} (φ : Bool → Bool) (w : BF n) :
    (∃ b, (fun y => φ (w y)) = fun _ => b) ∨ norm (fun y => φ (w y)) = norm w := by
  cases h0 : φ false <;> cases h1 : φ true
  · have : ∀ a, φ a = false := by intro a; cases a <;> assumption
    exact Or.inl ⟨false, funext fun y => this _⟩
  · have : ∀ a, φ a = a := by intro a; cases a <;> assumption
    right; simp only [this]
  · have : ∀ a, φ a = !a := by intro a; cases a <;> assumption
    right; simp only [this]; exact norm_not w
  · have : ∀ a, φ a = true := by intro a; cases a <;> assumption
    exact Or.inl ⟨true, funext fun y => this _⟩

/-! ### Straight-line families -/

/-- A wire over the family `S`: a constant, a projection, or a member of `S`. -/
def IsWire {n : ℕ} (S : Finset (BF n)) (u : BF n) : Prop := Atom u ∨ u ∈ S

/-- Straight-line families: built by repeatedly adding a binary operation applied to two wires. -/
inductive SL {n : ℕ} : Finset (BF n) → Prop
  | empty : SL ∅
  | step {S : Finset (BF n)} (op : Bool → Bool → Bool) (u v : BF n) :
      SL S → IsWire S u → IsWire S v → SL (insert (fun x => op (u x) (v x)) S)

/-- Number of distinct non-trivial classes (up to complement) in `S`. -/
noncomputable def N {n : ℕ} (S : Finset (BF n)) : ℕ :=
  ((S.image norm).filter (fun f => ¬Triv f)).card

theorem N_le_card {n : ℕ} (S : Finset (BF n)) : N S ≤ S.card :=
  (Finset.card_filter_le _ _).trans Finset.card_image_le

theorem isWire_r {n : ℕ} (c : Bool) {S : Finset (BF (n + 1))} {u : BF (n + 1)}
    (h : IsWire S u) : IsWire (S.image (r c)) (r c u) := by
  rcases h with h | h
  · exact Or.inl (atom_r c h)
  · exact Or.inr (Finset.mem_image_of_mem _ h)

theorem sl_r {n : ℕ} (c : Bool) {S : Finset (BF (n + 1))} (h : SL S) : SL (S.image (r c)) := by
  induction h with
  | empty => rw [Finset.image_empty]; exact SL.empty
  | step op u v _ hu hv ih =>
    rw [Finset.image_insert]
    exact SL.step op (r c u) (r c v) ih (isWire_r c hu) (isWire_r c hv)

theorem mixed {n : ℕ} {S : Finset (BF (n + 1))} (op : Bool → Bool → Bool) (u v : BF (n + 1))
    (hu : OnlyLast u) (hv : Indep v) (hvw : IsWire S v) (c : Bool) :
    Triv (r c (fun x => op (u x) (v x))) ∨
      ∃ h ∈ S, ¬Triv h ∧ Indep h ∧ norm (r c h) = norm (r c (fun x => op (u x) (v x))) := by
  obtain ⟨b, hb⟩ := hu c
  have e : r c (fun x => op (u x) (v x)) = fun y => op b (r c v y) := by
    funext y
    change op (r c u y) (r c v y) = _
    rw [hb]
  rw [e]
  rcases comp_bool (op b) (r c v) with h | h
  · exact Or.inl (Or.inl h)
  · by_cases hT : Triv v
    · exact Or.inl ((triv_congr h).2 (triv_r c hT))
    · exact Or.inr ⟨v, hvw.resolve_left (fun ha => hT (atom_triv ha)), hT, hv, h.symm⟩

theorem first_dep_gate {n : ℕ} {S : Finset (BF (n + 1))} (hS : SL S)
    (hex : ∃ f ∈ S, ¬Triv f ∧ ¬Indep f) :
    ∃ g ∈ S, ¬Triv g ∧ ¬Indep g ∧
      ∀ c, Triv (r c g) ∨ ∃ h ∈ S, ¬Triv h ∧ Indep h ∧ norm (r c h) = norm (r c g) := by
  induction hS with
  | empty => obtain ⟨f, hf, _⟩ := hex; simp at hf
  | @step S op u v _ hu hv ih =>
    by_cases hex' : ∃ f ∈ S, ¬Triv f ∧ ¬Indep f
    · obtain ⟨g, hg, hgT, hgI, hgc⟩ := ih hex'
      refine ⟨g, Finset.mem_insert_of_mem hg, hgT, hgI, fun c => ?_⟩
      rcases hgc c with h | ⟨h, hh, hrest⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, Finset.mem_insert_of_mem hh, hrest⟩
    · have hall : ∀ f ∈ S, ¬Triv f → Indep f := by
        intro f hf hT
        by_contra hI
        exact hex' ⟨f, hf, hT, hI⟩
      obtain ⟨f, hf, hT, hI⟩ := hex
      rcases Finset.mem_insert.1 hf with rfl | hf
      swap
      · exact absurd (hall f hf hT) hI
      refine ⟨_, Finset.mem_insert_self _ _, hT, hI, fun c => ?_⟩
      have wire : ∀ w, IsWire S w → Indep w ∨ OnlyLast w := by
        intro w hw
        rcases hw with hw | hw
        · exact triv_cases_last (atom_triv hw)
        · by_cases hwT : Triv w
          · exact triv_cases_last hwT
          · exact Or.inl (hall w hw hwT)
      have lift : ∀ {g : BF (n + 1)},
          (Triv (r c g) ∨ ∃ h ∈ S, ¬Triv h ∧ Indep h ∧ norm (r c h) = norm (r c g)) →
          (Triv (r c g) ∨ ∃ h ∈ insert (fun x => op (u x) (v x)) S,
            ¬Triv h ∧ Indep h ∧ norm (r c h) = norm (r c g)) := by
        rintro g (h | ⟨h, hh, hrest⟩)
        · exact Or.inl h
        · exact Or.inr ⟨h, Finset.mem_insert_of_mem hh, hrest⟩
      rcases wire u hu with hui | hul <;> rcases wire v hv with hvi | hvl
      · exact absurd (fun y => by change op _ _ = op _ _; rw [hui y, hvi y]) hI
      · exact lift (mixed (fun a b => op b a) v u hvl hui hu c)
      · exact lift (mixed op u v hul hvi hv c)
      · refine absurd (onlyLast_triv fun c' => ?_) hT
        obtain ⟨bu, hbu⟩ := hul c'
        obtain ⟨bv, hbv⟩ := hvl c'
        refine ⟨op bu bv, ?_⟩
        funext y
        change op (r c' u y) (r c' v y) = _
        rw [hbu, hbv]

theorem count_step {n : ℕ} {S : Finset (BF (n + 1))} (c : Bool) {g t : BF (n + 1)}
    (hg : g ∈ S) (hgT : ¬Triv g) (hgI : ¬Indep g) (ht : t ∈ S) (htT : ¬Triv t)
    (hne : norm t ≠ norm g) (htr : Triv (r c t))
    (hgc : Triv (r c g) ∨ ∃ h ∈ S, ¬Triv h ∧ Indep h ∧ norm (r c h) = norm (r c g)) :
    N (S.image (r c)) + 2 ≤ N S := by
  set A := (S.image norm).filter (fun f => ¬Triv f) with hA
  have memA : ∀ f ∈ S, ¬Triv f → norm f ∈ A := fun f hf hT => by
    simp only [hA, Finset.mem_filter, Finset.mem_image]
    exact ⟨⟨f, hf, rfl⟩, by rwa [triv_norm]⟩
  have h1 : norm t ∈ A := memA t ht htT
  have h2 : norm g ∈ A.erase (norm t) := Finset.mem_erase.2 ⟨hne.symm, memA g hg hgT⟩
  have sub : ((S.image (r c)).image norm).filter (fun f => ¬Triv f) ⊆
      ((A.erase (norm t)).erase (norm g)).image (fun a => norm (r c a)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_image] at hx
    obtain ⟨⟨_, ⟨f, hf, rfl⟩, rfl⟩, hxT⟩ := hx
    have hfT : ¬Triv f := fun h => hxT (triv_norm.2 (triv_r c h))
    by_cases e1 : norm f = norm t
    · exact absurd (triv_norm.2 ((triv_congr (rho_congr c e1)).2 htr)) hxT
    · by_cases e2 : norm f = norm g
      · rcases hgc with hT | ⟨h, hh, hhT, hhI, hheq⟩
        · exact absurd (triv_norm.2 ((triv_congr (rho_congr c e2)).2 hT)) hxT
        · refine Finset.mem_image.2 ⟨norm h, Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2
            ⟨?_, memA h hh hhT⟩⟩, ?_⟩
          · exact fun e => hgI ((indep_congr e).1 hhI)
          · intro e
            apply hxT
            rw [rho_congr c e2, ← hheq, rho_congr c e]
            exact triv_norm.2 htr
          · rw [norm_r_norm, hheq, rho_congr c e2]
      · exact Finset.mem_image.2 ⟨norm f, Finset.mem_erase.2 ⟨e2, Finset.mem_erase.2
          ⟨e1, memA f hf hfT⟩⟩, norm_r_norm c f⟩
  have hle := (Finset.card_le_card sub).trans Finset.card_image_le
  have c1 := Finset.card_erase_add_one h1
  have c2 := Finset.card_erase_add_one h2
  change ((((S.image (r c)).image norm).filter (fun f => ¬Triv f)).card) + 2 ≤ A.card
  omega

/-! ### Thresholds -/

theorem weight_eq_sum {n : ℕ} (x : Fin n → Bool) :
    weight x = ∑ i, if x i = true then 1 else 0 := by
  unfold weight; rw [Finset.card_filter]

theorem weight_snocB {n : ℕ} (y : Fin n → Bool) (c : Bool) :
    weight (snocB y c) = weight y + if c = true then 1 else 0 := by
  rw [weight_eq_sum, weight_eq_sum, Fin.sum_univ_castSucc]; simp

theorem weight_le {n : ℕ} (x : Fin n → Bool) : weight x ≤ n := by
  simpa [weight] using Finset.card_le_univ (Finset.univ.filter fun i => x i = true)

@[simp] theorem weight_zero {n : ℕ} : weight (fun _ : Fin n => false) = 0 := by simp [weight]

@[simp] theorem weight_one {n : ℕ} : weight (fun _ : Fin n => true) = n := by simp [weight]

@[simp] theorem weight_single {n : ℕ} (i : Fin n) : weight (fun k => decide (k = i)) = 1 := by
  simp [weight, Finset.filter_eq']

theorem r_false_thr {n k : ℕ} : r false (thr (n + 1) k) = thr n k := by
  funext y; simp [r, thr, weight_snocB]

theorem r_true_thr {n k : ℕ} : r true (thr (n + 1) (k + 1)) = thr n k := by
  funext y; simp [r, thr, weight_snocB]

theorem r_false_and {n : ℕ} : r false (thr (n + 1) (n + 1)) = fun _ => false := by
  funext y
  have := weight_le y
  simp only [r, thr, weight_snocB, decide_eq_false_iff_not]
  simp; omega

theorem or_not_triv (m : ℕ) : ¬Triv (thr (m + 2) 1) := by
  rintro (⟨b, h⟩ | ⟨i, b, h⟩)
  · have h0 := congrFun h (fun _ => false)
    have h1 := congrFun h (fun _ => true)
    cases b <;> simp [thr] at h0 h1
  · have h0 := congrFun h (fun _ => false)
    simp [thr] at h0
    subst h0
    obtain ⟨j, hj⟩ := exists_ne i
    have h1 := congrFun h (fun k => decide (k = j))
    simp [thr, hj.symm] at h1

theorem and_not_triv (m : ℕ) : ¬Triv (thr (m + 2) (m + 2)) := by
  rintro (⟨b, h⟩ | ⟨i, b, h⟩)
  · have h0 := congrFun h (fun _ => false)
    have h1 := congrFun h (fun _ => true)
    cases b <;> simp [thr] at h0 h1
  · have h0 := congrFun h (fun _ => true)
    simp [thr] at h0
    subst h0
    have h1 := congrFun h (fun k => decide (k = i))
    simp [thr] at h1

theorem norm_or_ne_and (m : ℕ) : norm (thr (m + 2) 1) ≠ norm (thr (m + 2) (m + 2)) := by
  intro h
  rcases norm_eq_cases h with h | h
  · have h1 := congrFun h (fun k => decide (k = 0))
    simp [thr] at h1
  · have h1 := congrFun h (fun _ => false)
    simp [thr] at h1

theorem or_not_indep (m : ℕ) : ¬Indep (thr (m + 2) 1) := by
  intro h
  have := h (fun _ => false)
  simp [thr, weight_snocB] at this

/-- The list-level (here: finset-level) theorem: a straight-line family containing all
thresholds of `n` bits has at least `2n - 2` non-trivial classes. -/
theorem sl_bound : ∀ (n : ℕ) (S : Finset (BF n)), SL S →
    (∀ k, 1 ≤ k → k ≤ n → IsWire S (thr n k)) → 2 * n - 2 ≤ N S
  | 0, _, _, _ => by simp
  | 1, _, _, _ => by simp
  | m + 2, S, hS, hT => by
    have hor : thr (m + 2) 1 ∈ S :=
      (hT 1 le_rfl (by omega)).resolve_left fun h => or_not_triv m (atom_triv h)
    have hand : thr (m + 2) (m + 2) ∈ S :=
      (hT (m + 2) (by omega) le_rfl).resolve_left fun h => and_not_triv m (atom_triv h)
    obtain ⟨g, hg, hgT, hgI, hgc⟩ := first_dep_gate hS ⟨_, hor, or_not_triv m, or_not_indep m⟩
    obtain ⟨c, t, ht, htT, htn, htr⟩ :
        ∃ c t, t ∈ S ∧ ¬Triv t ∧ norm t ≠ norm g ∧ Triv (r c t) := by
      by_cases h : norm (thr (m + 2) (m + 2)) = norm g
      · refine ⟨true, _, hor, or_not_triv m, ?_, ?_⟩
        · rw [← h]; exact norm_or_ne_and m
        · rw [r_true_thr]; exact Or.inl ⟨true, by funext y; simp [thr]⟩
      · refine ⟨false, _, hand, and_not_triv m, h, ?_⟩
        rw [r_false_and]; exact Or.inl ⟨false, rfl⟩
    have hstep := count_step c hg hgT hgI ht htT htn htr (hgc c)
    have ih := sl_bound (m + 1) (S.image (r c)) (sl_r c hS) (by
      intro k hk1 hk2
      cases c
      · rw [← r_false_thr]; exact isWire_r false (hT k hk1 (by omega))
      · rw [← r_true_thr]; exact isWire_r true (hT (k + 1) (by omega) (by omega)))
    omega

/-! ### Circuits -/

universe v

variable {σ : Signature.{v}}

/-- The set of functions computed by the gates of a program. -/
noncomputable def gateSet {n g : ℕ} (p : Program σ n g) (I : Interpretation σ Bool) :
    Finset (BF n) :=
  Finset.univ.image (fun j => p.gateFunction I j)

theorem isWire_wireFunction {n g : ℕ} (p : Program σ n g) (I : Interpretation σ Bool)
    (w : Wire n g) : IsWire (gateSet p I) (p.wireFunction I w) := by
  cases w with
  | input i => exact Or.inl (Or.inr ⟨i, rfl⟩)
  | gate j => exact Or.inr (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩)

theorem gateSet_gate {n g : ℕ} (p : Program σ n g) (line : Line σ n g)
    (I : Interpretation σ Bool) :
    gateSet (p.gate line) I =
      insert ((p.gate line).gateFunction I (Fin.last g)) (gateSet p I) := by
  ext f
  simp only [gateSet, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.exists_fin_succ', Program.gateFunction_gate_castSucc]
  tauto

theorem sl_gateSet {n g : ℕ} (p : Program σ n g) (I : Interpretation σ Bool)
    (h : p.FanInAtMost 2) : SL (gateSet p I) := by
  induction p with
  | empty => simpa [gateSet] using (SL.empty (n := n))
  | @gate g p line ih =>
    obtain ⟨hp, ha⟩ := h
    rw [gateSet_gate]
    let u : BF n := if h : 0 < σ.Arity line.op then p.wireFunction I (line.wires ⟨0, h⟩)
      else fun _ => false
    let v : BF n := if h : 1 < σ.Arity line.op then p.wireFunction I (line.wires ⟨1, h⟩)
      else fun _ => false
    have hu : IsWire (gateSet p I) u := by
      by_cases h : 0 < σ.Arity line.op
      · simp only [u, h, ↓reduceDIte]; exact isWire_wireFunction p I _
      · simp only [u, h, ↓reduceDIte]; exact Or.inl (Or.inl ⟨false, rfl⟩)
    have hv : IsWire (gateSet p I) v := by
      by_cases h : 1 < σ.Arity line.op
      · simp only [v, h, ↓reduceDIte]; exact isWire_wireFunction p I _
      · simp only [v, h, ↓reduceDIte]; exact Or.inl (Or.inl ⟨false, rfl⟩)
    have e : (p.gate line).gateFunction I (Fin.last g) =
        fun x => (fun a b => I line.op (fun i => if i.val = 0 then a else b)) (u x) (v x) := by
      rw [Program.gateFunction_gate_last]
      funext x
      unfold Line.eval
      congr 1
      funext i
      by_cases h0 : i.val = 0
      · have hpos : 0 < σ.Arity line.op := by have := i.isLt; omega
        have hi : i = ⟨0, hpos⟩ := Fin.ext h0
        simp only [u, hpos, hi, ↓reduceDIte, ↓reduceIte]
        rfl
      · have h1 : i.val = 1 := by have := i.isLt; omega
        have hpos : 1 < σ.Arity line.op := by have := i.isLt; omega
        have hi : i = ⟨1, hpos⟩ := Fin.ext h1
        simp only [v, hpos, hi, ↓reduceDIte]
        rfl
    rw [e]
    exact SL.step (fun a b => I line.op (fun i => if i.val = 0 then a else b)) u v (ih hp) hu hv

/-- Any circuit of fan-in at most 2, over any basis, that outputs all `n` threshold functions
of `n` bits has at least `2n - 2` gates. -/
theorem thresholds_size_ge_of_fanIn {n m : ℕ} (I : Interpretation σ Bool) (C : Circuit σ n m)
    (hC : C.FanInAtMost 2)
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∃ o : Fin m, ∀ x, C.eval I x o = decide (k ≤ weight x)) :
    2 * n - 2 ≤ C.size := by
  have hb := sl_bound n (gateSet C.program I) (sl_gateSet C.program I hC) (by
    intro k hk1 hk2
    obtain ⟨o, ho⟩ := h k hk1 hk2
    have : thr n k = C.program.wireFunction I (C.outputs o) := by
      funext x; exact (ho x).symm
    rw [this]
    exact isWire_wireFunction _ _ _)
  have hc : (gateSet C.program I).card ≤ C.size := by
    simpa [gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin C.size)))
      (f := fun j => C.program.gateFunction I j))
  exact hb.trans ((N_le_card _).trans hc)

theorem fanInAtMost_two_full {n g : ℕ} (p : Program (fullSignature 2 Bool) n g) :
    p.FanInAtMost 2 := by
  induction p with
  | empty => trivial
  | gate p line ih =>
    refine ⟨ih, ?_⟩
    rcases hop : line.op with f | b <;> simp [fullSignature]

/-- Any circuit over the full binary basis that outputs all `n` threshold functions of `n` bits
has at least `2n - 2` gates. -/
theorem thresholds_size_ge {n m : ℕ} (C : Circuit (fullSignature 2 Bool) n m)
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ∃ o : Fin m, ∀ x, C.eval fullInterpretation x o = decide (k ≤ weight x)) :
    2 * n - 2 ≤ C.size :=
  thresholds_size_ge_of_fanIn fullInterpretation C (fanInAtMost_two_full C.program) h

end SortVsCheck
