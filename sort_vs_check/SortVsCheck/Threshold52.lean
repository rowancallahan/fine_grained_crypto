module

public import SortVsCheck.Threshold

/-!
# Computing all thresholds needs `3n - 4` gates (hence `⌊5n/2⌋ - 3`)

Strengthening of `SortVsCheck.sl_bound`. For `n ≥ 3` variables we show that some single
variable `x` and constant `c` kill three classes of non-trivial gate functions:

* `g`, the first non-trivial gate (a function of two variables `x, y`);
* `g*`, the first non-trivial gate that does not factor through `g`; one of its inputs is
  `± x` or `± y`, and that is the variable we restrict;
* the AND or the OR of all variables (whichever is not the class of `g*`).

So `N(n) ≥ N(n-1) + 3` for `n ≥ 3`, and with `N(2) ≥ 2` we get `N(n) ≥ 3n - 4`.
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits

open scoped Classical

/-! ### Restricting an arbitrary variable -/

/-- Insert the bit `c` at position `x`. -/
def ins {n : ℕ} (x : Fin (n + 1)) (c : Bool) (w : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.insertNth (α := fun _ => Bool) x c w

@[simp] theorem ins_same {n : ℕ} (x : Fin (n + 1)) (c : Bool) (w : Fin n → Bool) :
    ins x c w x = c := by simp [ins]

@[simp] theorem ins_succAbove {n : ℕ} (x : Fin (n + 1)) (c : Bool) (w : Fin n → Bool)
    (j : Fin n) : ins x c w (x.succAbove j) = w j := by simp [ins]

/-- Restrict variable `x` to `c`. -/
def rs {n : ℕ} (x : Fin (n + 1)) (c : Bool) (f : BF (n + 1)) : BF n := fun w => f (ins x c w)

theorem norm_rs_norm {n : ℕ} (x : Fin (n + 1)) (c : Bool) (f : BF (n + 1)) :
    norm (rs x c (norm f)) = norm (rs x c f) := by
  rcases norm_cases f with h | h <;> rw [h]
  exact norm_not (rs x c f)

theorem rs_congr {n : ℕ} (x : Fin (n + 1)) (c : Bool) {f g : BF (n + 1)}
    (h : norm f = norm g) : norm (rs x c f) = norm (rs x c g) := by
  rw [← norm_rs_norm, h, norm_rs_norm]

theorem triv_rs {n : ℕ} (x : Fin (n + 1)) (c : Bool) {f : BF (n + 1)} (h : Triv f) :
    Triv (rs x c f) := by
  rcases h with ⟨b, rfl⟩ | ⟨i, b, rfl⟩
  · exact Or.inl ⟨b, rfl⟩
  · rcases Fin.eq_self_or_eq_succAbove x i with rfl | ⟨j, rfl⟩
    · exact Or.inl ⟨xor b c, by funext y; simp [rs]⟩
    · exact Or.inr ⟨j, b, by funext y; simp [rs]⟩

theorem atom_rs {n : ℕ} (x : Fin (n + 1)) (c : Bool) {f : BF (n + 1)} (h : Atom f) :
    Atom (rs x c f) := by
  rcases h with ⟨b, rfl⟩ | ⟨i, rfl⟩
  · exact Or.inl ⟨b, rfl⟩
  · rcases Fin.eq_self_or_eq_succAbove x i with rfl | ⟨j, rfl⟩
    · exact Or.inl ⟨c, by funext y; simp [rs]⟩
    · exact Or.inr ⟨j, by funext y; simp [rs]⟩

theorem isWire_rs {n : ℕ} (x : Fin (n + 1)) (c : Bool) {S : Finset (BF (n + 1))}
    {u : BF (n + 1)} (h : IsWire S u) : IsWire (S.image (rs x c)) (rs x c u) := by
  rcases h with h | h
  · exact Or.inl (atom_rs x c h)
  · exact Or.inr (Finset.mem_image_of_mem _ h)

theorem sl_rs {n : ℕ} (x : Fin (n + 1)) (c : Bool) {S : Finset (BF (n + 1))} (h : SL S) :
    SL (S.image (rs x c)) := by
  induction h with
  | empty => rw [Finset.image_empty]; exact SL.empty
  | step op u v _ hu hv ih =>
    rw [Finset.image_insert]
    exact SL.step op (rs x c u) (rs x c v) ih (isWire_rs x c hu) (isWire_rs x c hv)

theorem weight_ins {n : ℕ} (x : Fin (n + 1)) (c : Bool) (w : Fin n → Bool) :
    weight (ins x c w) = weight w + if c = true then 1 else 0 := by
  rw [weight_eq_sum, weight_eq_sum, Fin.sum_univ_succAbove _ x]
  simp [add_comm]

theorem rs_false_thr {n k : ℕ} (x : Fin (n + 1)) : rs x false (thr (n + 1) k) = thr n k := by
  funext y; simp [rs, thr, weight_ins]

theorem rs_true_thr {n k : ℕ} (x : Fin (n + 1)) :
    rs x true (thr (n + 1) (k + 1)) = thr n k := by
  funext y; simp [rs, thr, weight_ins]

theorem rs_false_and {n : ℕ} (x : Fin (n + 1)) :
    rs x false (thr (n + 1) (n + 1)) = fun _ => false := by
  funext y
  have := weight_le y
  simp only [rs, thr, weight_ins, decide_eq_false_iff_not]
  simp; omega

/-! ### Dropping three classes -/

theorem drop3 {n : ℕ} {S : Finset (BF (n + 1))} (x : Fin (n + 1)) (c : Bool)
    {a g gs : BF (n + 1)} (ha : a ∈ S) (haT : ¬Triv a) (hg : g ∈ S) (hgT : ¬Triv g)
    (hgs : gs ∈ S) (hgsT : ¬Triv gs)
    (d1 : norm a ≠ norm g) (d2 : norm a ≠ norm gs) (d3 : norm g ≠ norm gs)
    (ta : Triv (rs x c a)) (tg : Triv (rs x c g))
    (tgs : Triv (rs x c gs) ∨
      ∃ h ∈ S, ¬Triv h ∧ norm h ≠ norm gs ∧ norm (rs x c h) = norm (rs x c gs)) :
    N (S.image (rs x c)) + 3 ≤ N S := by
  set A := (S.image norm).filter (fun f => ¬Triv f) with hA
  have memA : ∀ f ∈ S, ¬Triv f → norm f ∈ A := fun f hf hT => by
    simp only [hA, Finset.mem_filter, Finset.mem_image]
    exact ⟨⟨f, hf, rfl⟩, by rwa [triv_norm]⟩
  have h1 : norm a ∈ A := memA a ha haT
  have h2 : norm g ∈ A.erase (norm a) := Finset.mem_erase.2 ⟨d1.symm, memA g hg hgT⟩
  have h3 : norm gs ∈ (A.erase (norm a)).erase (norm g) :=
    Finset.mem_erase.2 ⟨d3.symm, Finset.mem_erase.2 ⟨d2.symm, memA gs hgs hgsT⟩⟩
  have dead : ∀ {f t : BF (n + 1)}, norm f = norm t → Triv (rs x c t) →
      Triv (norm (rs x c f)) := fun e ht => triv_norm.2 ((triv_congr (rs_congr x c e)).2 ht)
  have sub : ((S.image (rs x c)).image norm).filter (fun f => ¬Triv f) ⊆
      (((A.erase (norm a)).erase (norm g)).erase (norm gs)).image
        (fun a => norm (rs x c a)) := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_image] at hz
    obtain ⟨⟨_, ⟨f, hf, rfl⟩, rfl⟩, hzT⟩ := hz
    have hfT : ¬Triv f := fun h => hzT (triv_norm.2 (triv_rs x c h))
    have mem3 : ∀ h ∈ S, ¬Triv h → norm h ≠ norm gs → norm h ≠ norm g → norm h ≠ norm a →
        norm h ∈ ((A.erase (norm a)).erase (norm g)).erase (norm gs) :=
      fun h hh hhT e3 e2 e1 => Finset.mem_erase.2 ⟨e3, Finset.mem_erase.2
        ⟨e2, Finset.mem_erase.2 ⟨e1, memA h hh hhT⟩⟩⟩
    by_cases e1 : norm f = norm a
    · exact absurd (dead e1 ta) hzT
    by_cases e2 : norm f = norm g
    · exact absurd (dead e2 tg) hzT
    by_cases e3 : norm f = norm gs
    · rcases tgs with hT | ⟨h, hh, hhT, hne, hheq⟩
      · exact absurd (dead e3 hT) hzT
      · have hz' : norm (rs x c f) = norm (rs x c h) := by rw [rs_congr x c e3, hheq]
        refine Finset.mem_image.2 ⟨norm h, mem3 h hh hhT hne ?_ ?_, ?_⟩
        · intro e; apply hzT; rw [hz']; exact dead e tg
        · intro e; apply hzT; rw [hz']; exact dead e ta
        · rw [norm_rs_norm, hz']
    · exact Finset.mem_image.2 ⟨norm f, mem3 f hf hfT e3 e2 e1, norm_rs_norm x c f⟩
  have hle := (Finset.card_le_card sub).trans Finset.card_image_le
  have c1 := Finset.card_erase_add_one h1
  have c2 := Finset.card_erase_add_one h2
  have c3 := Finset.card_erase_add_one h3
  change ((((S.image (rs x c)).image norm).filter (fun f => ¬Triv f)).card) + 3 ≤ A.card
  omega

/-! ### First element with a property -/

theorem sl_first {n : ℕ} {S : Finset (BF n)} (hS : SL S) (P : BF n → Prop)
    (hex : ∃ f ∈ S, P f) :
    ∃ (S0 : Finset (BF n)) (op : Bool → Bool → Bool) (u v : BF n),
      S0 ⊆ S ∧ IsWire S0 u ∧ IsWire S0 v ∧ (∀ f ∈ S0, ¬P f) ∧
      (fun x => op (u x) (v x)) ∈ S ∧ P (fun x => op (u x) (v x)) := by
  induction hS with
  | empty => obtain ⟨f, hf, _⟩ := hex; simp at hf
  | @step S op u v _ hu hv ih =>
    by_cases hex' : ∃ f ∈ S, P f
    · obtain ⟨S0, op', u', v', hsub, hu', hv', hall, hm, hP⟩ := ih hex'
      exact ⟨S0, op', u', v', hsub.trans (Finset.subset_insert _ _), hu', hv', hall,
        Finset.mem_insert_of_mem hm, hP⟩
    · obtain ⟨f, hf, hP⟩ := hex
      rcases Finset.mem_insert.1 hf with rfl | hf
      · exact ⟨S, op, u, v, Finset.subset_insert _ _, hu, hv,
          fun f hf hPf => hex' ⟨f, hf, hPf⟩, Finset.mem_insert_self _ _, hP⟩
      · exact absurd ⟨f, hf, hP⟩ hex'

theorem triv_comp {n : ℕ} (φ : Bool → Bool) {w : BF n} (h : Triv w) :
    Triv (fun y => φ (w y)) := by
  rcases comp_bool φ w with h' | h'
  · exact Or.inl h'
  · exact (triv_congr h').2 h

theorem triv_proj {n : ℕ} (i : Fin n) : Triv (fun z : Fin n → Bool => z i) :=
  Or.inr ⟨i, false, by funext z; simp⟩

theorem two_var {n : ℕ} (op : Bool → Bool → Bool) {u v : BF n} (hu : Triv u) (hv : Triv v)
    (hT : ¬Triv (fun z => op (u z) (v z))) :
    ∃ (x y : Fin n) (G : Bool → Bool → Bool), x ≠ y ∧
      (fun z => op (u z) (v z)) = fun z => G (z x) (z y) := by
  rcases hu with ⟨b, rfl⟩ | ⟨i, b, rfl⟩
  · exact absurd (triv_comp (op b) hv) hT
  rcases hv with ⟨b', rfl⟩ | ⟨j, b', rfl⟩
  · exact absurd (triv_comp (fun a => op a b') (Or.inr ⟨i, b, rfl⟩)) hT
  by_cases hij : i = j
  · subst hij
    exact absurd (triv_comp (fun a => op (xor b a) (xor b' a)) (triv_proj i)) hT
  · exact ⟨i, j, fun a c => op (xor b a) (xor b' c), hij, rfl⟩

/-! ### Factoring through `g` -/

/-- `f` depends on the variables `x, y` only through `G (z x) (z y)`. -/
def Fac {n : ℕ} (x y : Fin n) (G : Bool → Bool → Bool) (f : BF n) : Prop :=
  ∀ z z' : Fin n → Bool, (∀ i, i ≠ x → i ≠ y → z i = z' i) →
    G (z x) (z y) = G (z' x) (z' y) → f z = f z'

theorem fac_symm {n : ℕ} {x y : Fin n} {G : Bool → Bool → Bool} {f : BF n} :
    Fac y x (fun a b => G b a) f ↔ Fac x y G f := by
  constructor <;> intro h z z' h1 h2 <;> exact h z z' (fun i hi hj => h1 i hj hi) h2

theorem fac_op {n : ℕ} {x y : Fin n} {G : Bool → Bool → Bool} (op : Bool → Bool → Bool)
    {u v : BF n} (hu : Fac x y G u) (hv : Fac x y G v) :
    Fac x y G (fun z => op (u z) (v z)) := by
  intro z z' h1 h2
  change op (u z) (v z) = op (u z') (v z')
  rw [hu z z' h1 h2, hv z z' h1 h2]

theorem fac_of_norm_eq {n : ℕ} {x y : Fin n} {G : Bool → Bool → Bool} {f f' : BF n}
    (h : norm f = norm f') (hf : Fac x y G f) : Fac x y G f' := by
  rcases norm_eq_cases h.symm with rfl | rfl
  · exact hf
  · intro z z' h1 h2
    change (!f z) = !f z'
    rw [hf z z' h1 h2]

theorem triv_nonfac {n : ℕ} {x y : Fin n} {G : Bool → Bool → Bool} {f : BF n}
    (hT : Triv f) (hF : ¬Fac x y G f) :
    ∃ b, f = (fun z => xor b (z x)) ∨ f = fun z => xor b (z y) := by
  rcases hT with ⟨b, rfl⟩ | ⟨i, b, rfl⟩
  · exact absurd (fun _ _ _ _ => rfl) hF
  · by_cases hx : i = x
    · subst hx; exact ⟨b, Or.inl rfl⟩
    by_cases hy : i = y
    · subst hy; exact ⟨b, Or.inr rfl⟩
    refine absurd (fun z z' h1 _ => ?_) hF
    change xor b (z i) = xor b (z' i)
    rw [h1 i hx hy]

/-! ### Thresholds on at least three variables -/

theorem weight_pair {n : ℕ} {x y : Fin n} (hxy : x ≠ y) :
    weight (fun k => decide (k = x) || decide (k = y)) = 2 := by
  have : (Finset.univ.filter fun k => (decide (k = x) || decide (k = y)) = true) = {x, y} := by
    ext k; simp
  unfold weight
  rw [this, Finset.card_pair hxy]

theorem weight_lt_of_false {n : ℕ} {z : Fin n → Bool} {w : Fin n} (h : z w = false) :
    weight z < n := by
  have hs : (Finset.univ.filter fun i => z i = true) ⊂ Finset.univ :=
    Finset.filter_ssubset.2 ⟨w, Finset.mem_univ _, by simp [h]⟩
  simpa [weight] using Finset.card_lt_card hs

theorem exists_third {m : ℕ} (x y : Fin (m + 3)) : ∃ w, w ≠ x ∧ w ≠ y := by
  by_contra h
  push Not at h
  have hsub : (Finset.univ : Finset (Fin (m + 3))) ⊆ {x, y} := by
    intro w _
    by_cases hw : w = x
    · simp [hw]
    · simp [h w hw]
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_le_two (a := x) (b := y)
  simp at h1
  omega

theorem thr2_not_triv (m : ℕ) : ¬Triv (thr (m + 3) 2) := by
  rintro (⟨b, h⟩ | ⟨i, b, h⟩)
  · have h0 := congrFun h (fun _ => false)
    have h1 := congrFun h (fun _ => true)
    cases b <;> simp [thr] at h0 h1
  · have h0 := congrFun h (fun _ => false)
    simp [thr] at h0
    subst h0
    have h1 := congrFun h (fun k => decide (k = i))
    simp [thr] at h1

theorem exists_nonfac {m : ℕ} {x y : Fin (m + 3)} (hxy : x ≠ y) (G : Bool → Bool → Bool) :
    ¬Fac x y G (thr (m + 3) 1) ∨ ¬Fac x y G (thr (m + 3) 2) := by
  have hyx := hxy.symm
  by_cases h1 : G false false = G true false
  · left; intro hF
    have := hF (fun _ => false) (fun k => decide (k = x)) (by intro i hx hy; simp [hx])
      (by simpa [hyx] using h1)
    simp [thr] at this
  by_cases h2 : G false false = G false true
  · left; intro hF
    have := hF (fun _ => false) (fun k => decide (k = y)) (by intro i hx hy; simp [hy])
      (by simpa [hxy] using h2)
    simp [thr] at this
  by_cases h3 : G false false = G true true
  · left; intro hF
    have := hF (fun _ => false) (fun k => decide (k = x) || decide (k = y))
      (by intro i hx hy; simp [hx, hy]) (by simpa using h3)
    simp [thr, weight_pair hxy] at this
  · right; intro hF
    have h4 : G true false = G true true := by
      cases hA : G false false <;> cases hB : G true false <;> cases hC : G true true <;>
        simp_all
    have := hF (fun k => decide (k = x)) (fun k => decide (k = x) || decide (k = y))
      (by intro i hx hy; simp [hx, hy]) (by simpa [hyx] using h4)
    simp [thr, weight_pair hxy] at this

theorem or_ne_g {m : ℕ} (x y : Fin (m + 3)) (G : Bool → Bool → Bool) :
    norm (thr (m + 3) 1) ≠ norm (fun z => G (z x) (z y)) := by
  obtain ⟨w, hwx, hwy⟩ := exists_third x y
  intro h
  rcases norm_eq_cases h with h | h
  all_goals
    have h0 := congrFun h (fun _ => false)
    have h1 := congrFun h (fun k => decide (k = w))
    simp [thr, Ne.symm hwx, Ne.symm hwy] at h0 h1
    simp [h0] at h1

theorem and_ne_g {m : ℕ} (x y : Fin (m + 3)) (G : Bool → Bool → Bool) :
    norm (thr (m + 3) (m + 3)) ≠ norm (fun z => G (z x) (z y)) := by
  obtain ⟨w, hwx, hwy⟩ := exists_third x y
  intro h
  have hw : ¬ (m + 3 ≤ weight (fun k : Fin (m + 3) => !decide (k = w))) := by
    have := weight_lt_of_false (z := fun k : Fin (m + 3) => !decide (k = w)) (w := w) (by simp)
    omega
  rcases norm_eq_cases h with h | h
  all_goals
    have h0 := congrFun h (fun _ => true)
    have h1 := congrFun h (fun k => !decide (k = w))
    simp [thr, hw, Ne.symm hwx, Ne.symm hwy] at h0 h1
    rw [h0] at h1; cases h1

/-! ### The step: one variable kills three classes -/

theorem core {m : ℕ} {S : Finset (BF (m + 3))} (x y : Fin (m + 3)) (hxy : x ≠ y)
    (G : Bool → Bool → Bool) (hg : (fun z => G (z x) (z y)) ∈ S)
    (hgT : ¬Triv (fun z : Fin (m + 3) → Bool => G (z x) (z y)))
    (hor : thr (m + 3) 1 ∈ S) (hand : thr (m + 3) (m + 3) ∈ S)
    {S1 : Finset (BF (m + 3))} (hS1 : S1 ⊆ S) (hall : ∀ f ∈ S1, Triv f ∨ Fac x y G f)
    (op : Bool → Bool → Bool) (b : Bool) (v : BF (m + 3)) (hv : IsWire S1 v)
    (hgs : (fun z => op (xor b (z x)) (v z)) ∈ S)
    (hgsT : ¬Triv (fun z => op (xor b (z x)) (v z)))
    (hgsF : ¬Fac x y G (fun z => op (xor b (z x)) (v z))) :
    ∃ c, N (S.image (rs x c)) + 3 ≤ N S := by
  obtain ⟨c, a, ha, haT, hane, hatr, hag⟩ : ∃ (c : Bool) (a : BF (m + 3)), a ∈ S ∧ ¬Triv a ∧
      norm a ≠ norm (fun z => op (xor b (z x)) (v z)) ∧ Triv (rs x c a) ∧
      norm a ≠ norm (fun z => G (z x) (z y)) := by
    by_cases h : norm (thr (m + 3) (m + 3)) = norm (fun z => op (xor b (z x)) (v z))
    · refine ⟨true, _, hor, or_not_triv (m + 1), ?_, ?_, or_ne_g x y G⟩
      · rw [← h]; exact norm_or_ne_and (m + 1)
      · rw [rs_true_thr]; exact Or.inl ⟨true, by funext y; simp [thr]⟩
    · refine ⟨false, _, hand, and_not_triv (m + 1), h, ?_, and_ne_g x y G⟩
      rw [rs_false_and]; exact Or.inl ⟨false, rfl⟩
  refine ⟨c, drop3 x c ha haT hg hgT hgs hgsT hag hane ?_ hatr ?_ ?_⟩
  · exact fun e => hgsF (fac_of_norm_eq e fun _ _ _ h => h)
  · obtain ⟨j, hj⟩ := (Fin.eq_self_or_eq_succAbove x y).resolve_left hxy.symm
    have e : rs x c (fun z => G (z x) (z y)) = fun w => G c ((fun w => w j) w) := by
      funext w; simp [rs, hj]
    rw [e]
    exact triv_comp (G c) (triv_proj j)
  · have e : rs x c (fun z => op (xor b (z x)) (v z)) = fun w => op (xor b c) (rs x c v w) := by
      funext w; simp [rs]
    rw [e]
    rcases comp_bool (op (xor b c)) (rs x c v) with h | h
    · exact Or.inl (Or.inl h)
    · by_cases hT : Triv v
      · exact Or.inl ((triv_congr h).2 (triv_rs x c hT))
      · have hvS1 : v ∈ S1 := hv.resolve_left fun ha => hT (atom_triv ha)
        have hvF : Fac x y G v := (hall v hvS1).resolve_left hT
        exact Or.inr ⟨v, hS1 hvS1, hT, fun e' => hgsF (fac_of_norm_eq e' hvF), h.symm⟩

theorem step3 {m : ℕ} {S : Finset (BF (m + 3))} (hS : SL S)
    (hT : ∀ k, 1 ≤ k → k ≤ m + 3 → IsWire S (thr (m + 3) k)) :
    ∃ x c, N (S.image (rs x c)) + 3 ≤ N S := by
  have hor : thr (m + 3) 1 ∈ S :=
    (hT 1 le_rfl (by omega)).resolve_left fun h => or_not_triv (m + 1) (atom_triv h)
  have hand : thr (m + 3) (m + 3) ∈ S :=
    (hT (m + 3) (by omega) le_rfl).resolve_left fun h => and_not_triv (m + 1) (atom_triv h)
  have h2 : thr (m + 3) 2 ∈ S :=
    (hT 2 (by omega) (by omega)).resolve_left fun h => thr2_not_triv m (atom_triv h)
  obtain ⟨S0, op0, u0, v0, -, hu0, hv0, hall0, hg, hgT⟩ :=
    sl_first hS (fun f => ¬Triv f) ⟨_, hor, or_not_triv (m + 1)⟩
  have tw : ∀ w, IsWire S0 w → Triv w := by
    rintro w (h | h)
    · exact atom_triv h
    · exact not_not.1 (hall0 w h)
  obtain ⟨x, y, G, hxy, hgeq⟩ := two_var op0 (tw _ hu0) (tw _ hv0) hgT
  rw [hgeq] at hg hgT
  have hex : ∃ f ∈ S, ¬Triv f ∧ ¬Fac x y G f := by
    rcases exists_nonfac hxy G with h | h
    · exact ⟨_, hor, or_not_triv (m + 1), h⟩
    · exact ⟨_, h2, thr2_not_triv m, h⟩
  obtain ⟨S1, op, u, v, hS1, hu, hv, hall1, hgs, hgsT, hgsF⟩ :=
    sl_first hS (fun f => ¬Triv f ∧ ¬Fac x y G f) hex
  have hall : ∀ f ∈ S1, Triv f ∨ Fac x y G f := by
    intro f hf
    by_contra h
    push Not at h
    exact hall1 f hf h
  have wc : ∀ w, IsWire S1 w →
      Fac x y G w ∨ ∃ b, w = (fun z => xor b (z x)) ∨ w = fun z => xor b (z y) := by
    intro w hw
    by_cases hF : Fac x y G w
    · exact Or.inl hF
    · right
      have hTw : Triv w := by
        rcases hw with h | h
        · exact atom_triv h
        · exact (hall w h).resolve_right hF
      exact triv_nonfac hTw hF
  have main : ∀ (op' : Bool → Bool → Bool) (w t : BF (m + 3)), IsWire S1 t →
      (∃ b, w = (fun z => xor b (z x)) ∨ w = fun z => xor b (z y)) →
      (fun z => op' (w z) (t z)) ∈ S → ¬Triv (fun z => op' (w z) (t z)) →
      ¬Fac x y G (fun z => op' (w z) (t z)) → ∃ x c, N (S.image (rs x c)) + 3 ≤ N S := by
    rintro op' w t ht ⟨b, rfl | rfl⟩ hm hTm hFm
    · obtain ⟨c, hc⟩ := core x y hxy G hg hgT hor hand hS1 hall op' b t ht hm hTm hFm
      exact ⟨x, c, hc⟩
    · obtain ⟨c, hc⟩ := core y x hxy.symm (fun a b => G b a) hg hgT hor hand hS1
        (fun f hf => (hall f hf).imp id fac_symm.2) op' b t ht hm hTm
        (fun h => hFm (fac_symm.1 h))
      exact ⟨y, c, hc⟩
  rcases wc u hu with hFu | hu'
  · rcases wc v hv with hFv | hv'
    · exact absurd (fac_op op hFu hFv) hgsF
    · exact main (fun a b => op b a) v u hu hv' hgs hgsT hgsF
  · exact main op u v hv hu' hgs hgsT hgsF

/-! ### The bounds -/

/-- A straight-line family containing all thresholds of `n` bits has at least `3n - 4`
non-trivial classes. -/
theorem sl_bound3 : ∀ (n : ℕ) (S : Finset (BF n)), SL S →
    (∀ k, 1 ≤ k → k ≤ n → IsWire S (thr n k)) → 3 * n - 4 ≤ N S
  | 0, _, _, _ => by simp
  | 1, _, _, _ => by simp
  | 2, S, hS, hT => sl_bound 2 S hS hT
  | m + 3, S, hS, hT => by
    obtain ⟨x, c, hstep⟩ := step3 hS hT
    have ih := sl_bound3 (m + 2) (S.image (rs x c)) (sl_rs x c hS) (by
      intro k hk1 hk2
      cases c
      · rw [← rs_false_thr x]; exact isWire_rs x false (hT k hk1 (by omega))
      · rw [← rs_true_thr x]; exact isWire_rs x true (hT (k + 1) (by omega) (by omega)))
    omega

theorem sl_bound52 (n : ℕ) (S : Finset (BF n)) (hS : SL S)
    (hT : ∀ k, 1 ≤ k → k ≤ n → IsWire S (thr n k)) : 5 * n / 2 - 3 ≤ N S := by
  have := sl_bound3 n S hS hT
  omega

universe v

/-- Any circuit of fan-in at most 2, over any basis, that outputs all `n` threshold functions
of `n` bits has at least `3n - 4` gates. -/
theorem thresholds_size_ge3_of_fanIn {σ : Signature.{v}} {n m : ℕ} (I : Interpretation σ Bool)
    (C : Circuit σ n m) (hC : C.FanInAtMost 2)
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∃ o : Fin m, ∀ x, C.eval I x o = decide (k ≤ weight x)) :
    3 * n - 4 ≤ C.size := by
  have hb := sl_bound3 n (gateSet C.program I) (sl_gateSet C.program I hC) (by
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

theorem thresholds_size_ge52_of_fanIn {σ : Signature.{v}} {n m : ℕ} (I : Interpretation σ Bool)
    (C : Circuit σ n m) (hC : C.FanInAtMost 2)
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∃ o : Fin m, ∀ x, C.eval I x o = decide (k ≤ weight x)) :
    5 * n / 2 - 3 ≤ C.size := by
  have := thresholds_size_ge3_of_fanIn I C hC h
  omega

/-- Any circuit over the full binary basis that outputs all `n` threshold functions of `n` bits
has at least `3n - 4` gates. -/
theorem thresholds_size_ge3 {n m : ℕ} (C : Circuit (fullSignature 2 Bool) n m)
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ∃ o : Fin m, ∀ x, C.eval fullInterpretation x o = decide (k ≤ weight x)) :
    3 * n - 4 ≤ C.size :=
  thresholds_size_ge3_of_fanIn fullInterpretation C (fanInAtMost_two_full C.program) h

theorem thresholds_size_ge52 {n m : ℕ} (C : Circuit (fullSignature 2 Bool) n m)
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ∃ o : Fin m, ∀ x, C.eval fullInterpretation x o = decide (k ≤ weight x)) :
    5 * n / 2 - 3 ≤ C.size := by
  have := thresholds_size_ge3 C h
  omega

end SortVsCheck
