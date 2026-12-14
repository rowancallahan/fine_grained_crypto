module

public import SortVsCheck.OneBit
public import SortVsCheck.MultiBit
public import Mathlib.Tactic.FinCases

/-!
# One-bit keys: `6` gates for `n = 3`, and `3n - 3` for `n ≥ 3`

`Threshold52.lean` proves `N(n) ≥ N(n-1) + 3` for `n ≥ 3` and starts from `N(2) ≥ 2`, which gives
`3n - 4`. Here we prove the exact value `N(3) ≥ 6` and restart the induction there.

The new idea for `n = 3`: **the majority `MAJ₃ = thr 3 2` needs three auxiliary classes, even
when `OR₃` and `AND₃` are given for free.** Call a function *free* if it is trivial or in the
class of `OR₃` or `AND₃`. Take

* `g`, the first non-trivial gate (a function of two variables `x, y`),
* `q₂`, the first gate that is not free and not in the class of `g`,
* `q₃`, the first gate that is not free and not in the class of `g` or `q₂`.

Then neither `q₂` nor `q₃` is in the class of `MAJ₃`, so `OR₃, MAJ₃, AND₃, g, q₂, q₃` are six
distinct classes. Indeed otherwise `MAJ₃` would be given by a formula with at most four free
leaves of one of three shapes, and each shape is refuted by evaluating at a few points:

* every such formula must contain the three literals (free functions other than `± x_d` do not
  change along the edges of the cube joining weight 1 to weight 2 in direction `d`, `MAJ₃` does);
* a leaf `OR₃` (`AND₃`) is constant on the inputs of weight `≥ 1` (`≤ 2`), where the read-once
  shape `Φ (x_i, G (x_j, x_k))` is still impossible (`R1a`, `R1b`);
* the two shapes with a repeated literal are impossible (`CR`, `BR`).
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits

open scoped Classical

/-! ### Evaluating thresholds of three bits -/

theorem thr3_1' (p : Fin 3 → Bool) : thr 3 1 p = (p 0 || p 1 || p 2) := by
  simp only [thr, weight_eq_sum, Fin.sum_univ_three]
  cases p 0 <;> cases p 1 <;> cases p 2 <;> simp

theorem thr3_2' (p : Fin 3 → Bool) : thr 3 2 p = (p 0 && p 1 || p 0 && p 2 || p 1 && p 2) := by
  simp only [thr, weight_eq_sum, Fin.sum_univ_three]
  cases p 0 <;> cases p 1 <;> cases p 2 <;> simp

theorem thr3_3' (p : Fin 3 → Bool) : thr 3 3 p = (p 0 && p 1 && p 2) := by
  simp only [thr, weight_eq_sum, Fin.sum_univ_three]
  cases p 0 <;> cases p 1 <;> cases p 2 <;> simp

section points

variable {i j k : Fin 3}

theorem thr3_1 (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (p : Fin 3 → Bool) :
    thr 3 1 p = (p i || p j || p k) := by
  rw [thr3_1']
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hjk ⊢ <;>
    cases p 0 <;> cases p 1 <;> cases p 2 <;> rfl

theorem thr3_2 (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (p : Fin 3 → Bool) :
    thr 3 2 p = (p i && p j || p i && p k || p j && p k) := by
  rw [thr3_2']
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hjk ⊢ <;>
    cases p 0 <;> cases p 1 <;> cases p 2 <;> rfl

theorem thr3_3 (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (p : Fin 3 → Bool) :
    thr 3 3 p = (p i && p j && p k) := by
  rw [thr3_3']
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hjk ⊢ <;>
    cases p 0 <;> cases p 1 <;> cases p 2 <;> rfl

/-- The point with value `a` at `i`, `b` at `j` and `c` elsewhere. -/
def pt (i j : Fin 3) (a b c : Bool) : Fin 3 → Bool :=
  fun t => if t = i then a else if t = j then b else c

theorem pt_i (a b c : Bool) : pt i j a b c i = a := by simp [pt]

theorem pt_j (hij : i ≠ j) (a b c : Bool) : pt i j a b c j = b := by simp [pt, hij.symm]

theorem pt_k (hik : i ≠ k) (hjk : j ≠ k) (a b c : Bool) : pt i j a b c k = c := by
  simp [pt, hik.symm, hjk.symm]

end points

/-! ### Four shapes that `MAJ₃` does not have -/

section core

variable {i j k : Fin 3}

/-- On inputs of weight `≥ 1`, `MAJ₃` is not a function of `x_i` and `G (x_j, x_k)`. -/
theorem R1a (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (G : Bool → Bool → Bool)
    (h : ∀ p q : Fin 3 → Bool, thr 3 1 p = true → thr 3 1 q = true → p i = q i →
      G (p j) (p k) = G (q j) (q k) → thr 3 2 p = thr 3 2 q) : False := by
  have ev := fun (a b c a' b' c' : Bool) => h (pt i j a b c) (pt i j a' b' c')
  simp only [thr3_1 hij hik hjk, thr3_2 hij hik hjk, pt_i, pt_j hij, pt_k hik hjk] at ev
  have h1 : G false true ≠ G true true := fun e => by
    simpa using ev false false true false true true (by simp) (by simp) rfl e
  have h2 : G false false ≠ G false true := fun e => by
    simpa using ev true false false true false true (by simp) (by simp) rfl e
  have h3 : G false false ≠ G true true := fun e => by
    simpa using ev true false false true true true (by simp) (by simp) rfl e
  revert h1 h2 h3
  cases G false false <;> cases G false true <;> cases G true true <;> simp

/-- On inputs of weight `≤ 2`, `MAJ₃` is not a function of `x_i` and `G (x_j, x_k)`. -/
theorem R1b (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (G : Bool → Bool → Bool)
    (h : ∀ p q : Fin 3 → Bool, thr 3 3 p = false → thr 3 3 q = false → p i = q i →
      G (p j) (p k) = G (q j) (q k) → thr 3 2 p = thr 3 2 q) : False := by
  have ev := fun (a b c a' b' c' : Bool) => h (pt i j a b c) (pt i j a' b' c')
  simp only [thr3_3 hij hik hjk, thr3_2 hij hik hjk, pt_i, pt_j hij, pt_k hik hjk] at ev
  have h1 : G false true ≠ G true true := fun e => by
    simpa using ev false false true false true true (by simp) (by simp) rfl e
  have h2 : G false false ≠ G false true := fun e => by
    simpa using ev true false false true false true (by simp) (by simp) rfl e
  have h3 : G false false ≠ G true true := fun e => by
    simpa using ev false false false false true true (by simp) (by simp) rfl e
  revert h1 h2 h3
  cases G false false <;> cases G false true <;> cases G true true <;> simp

/-- `MAJ₃` is not `Φ (x_i, Ψ (G (x_i, x_j), x_k))`. -/
theorem CR (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (Φ Ψ G : Bool → Bool → Bool)
    (h : ∀ p : Fin 3 → Bool, thr 3 2 p = Φ (p i) (Ψ (G (p i) (p j)) (p k))) : False := by
  have ev := fun (a b c : Bool) => h (pt i j a b c)
  simp only [thr3_2 hij hik hjk, pt_i, pt_j hij, pt_k hik hjk] at ev
  have e011 := ev false true true
  have e001 := ev false false true
  have e010 := ev false true false
  have e000 := ev false false false
  have e100 := ev true false false
  have e110 := ev true true false
  simp only [Bool.and_true, Bool.and_false, Bool.or_false, Bool.or_self,
    Bool.or_true, Bool.and_self] at e011 e001 e010 e000 e100 e110
  cases hA : G false false <;> cases hB : G false true <;> cases hC : G true false <;>
    cases hD : G true true <;> simp only [hA, hB, hC, hD] at e011 e001 e010 e000 e100 e110 <;>
    cases hE : Ψ false false <;> cases hF : Ψ false true <;> cases hG : Ψ true false <;>
    cases hH : Ψ true true <;> simp only [hE, hF, hG, hH] at e011 e001 e010 e000 e100 e110 <;>
    grind

/-- `MAJ₃` is not `Φ (G (x_i, x_j), G₂ (x_k, x_i))`. -/
theorem BR (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (Φ G G2 : Bool → Bool → Bool)
    (h : ∀ p : Fin 3 → Bool, thr 3 2 p = Φ (G (p i) (p j)) (G2 (p k) (p i))) : False := by
  have ev := fun (a b c : Bool) => h (pt i j a b c)
  simp only [thr3_2 hij hik hjk, pt_i, pt_j hij, pt_k hik hjk] at ev
  have e000 := ev false false false
  have e010 := ev false true false
  have e001 := ev false false true
  have e011 := ev false true true
  have e110 := ev true true false
  have e101 := ev true false true
  have e111 := ev true true true
  have e100 := ev true false false
  simp only [Bool.and_true, Bool.and_false, Bool.or_false, Bool.or_self,
    Bool.or_true, Bool.and_self] at e000 e010 e001 e011 e110 e101 e111 e100
  cases hA : G false false <;> cases hB : G false true <;> cases hC : G true false <;>
    cases hD : G true true <;>
    simp only [hA, hB, hC, hD] at e000 e010 e001 e011 e110 e101 e111 e100 <;>
    cases hE : G2 false false <;> cases hF : G2 false true <;> cases hG : G2 true false <;>
    cases hH : G2 true true <;>
    simp only [hE, hF, hG, hH] at e000 e010 e001 e011 e110 e101 e111 e100 <;>
    grind

end core

/-! ### Free leaves -/

/-- The free leaves: a variable, `OR₃` or `AND₃`. -/
def IsLeaf (ℓ : BF 3) : Prop := (∃ m : Fin 3, ℓ = fun p => p m) ∨ ℓ = thr 3 1 ∨ ℓ = thr 3 3

theorem isLeaf_lit (m : Fin 3) : IsLeaf (fun p => p m) := Or.inl ⟨m, rfl⟩

theorem lit_inj {a b : Fin 3} (h : (fun p : Fin 3 → Bool => p a) = fun p => p b) : a = b := by
  have := congrFun h (fun t => decide (t = a))
  exact (by simpa using this : b = a).symm

theorem fin3_cases {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (m : Fin 3) :
    m = i ∨ m = j ∨ m = k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp at hij hik hjk ⊢

/-- A leaf other than `x_d` takes the same value at the two ends of an edge in direction `d`
joining weight 1 to weight 2. -/
theorem leaf_noflip {ℓ : BF 3} (hℓ : IsLeaf ℓ) {d e : Fin 3} (hde : d ≠ e)
    (hne : (fun p : Fin 3 → Bool => p d) ≠ ℓ) :
    ℓ (fun t => decide (t = e)) = ℓ (fun t => decide (t = e) || decide (t = d)) := by
  rcases hℓ with ⟨m, rfl⟩ | rfl | rfl
  · have hmd : m ≠ d := fun h => hne (by rw [h])
    simp [hmd]
  · simp [thr, weight_pair hde.symm]
  · simp [thr, weight_pair hde.symm]

/-- If `MAJ₃` is determined by a list of leaves, every variable is in the list. -/
theorem cover {L : List (BF 3)} (hL : ∀ ℓ ∈ L, IsLeaf ℓ)
    (hdep : ∀ p q : Fin 3 → Bool, (∀ ℓ ∈ L, ℓ p = ℓ q) → thr 3 2 p = thr 3 2 q) (d : Fin 3) :
    (fun p : Fin 3 → Bool => p d) ∈ L := by
  by_contra hmem
  obtain ⟨e, hde⟩ := exists_ne d
  have := hdep _ _ fun ℓ hℓ => leaf_noflip (hL ℓ hℓ) hde.symm fun h => hmem (h ▸ hℓ)
  simp [thr, weight_pair hde] at this

/-- `MAJ₃` is not `Φ (ℓ₁, G (ℓ₂, ℓ₃))` for free leaves `ℓ₁, ℓ₂, ℓ₃`. -/
theorem NM2 {ℓ1 ℓ2 ℓ3 : BF 3} (h1 : IsLeaf ℓ1) (h2 : IsLeaf ℓ2) (h3 : IsLeaf ℓ3)
    (Φ G : Bool → Bool → Bool) (h : thr 3 2 = fun p => Φ (ℓ1 p) (G (ℓ2 p) (ℓ3 p))) : False := by
  have hc := cover (L := [ℓ1, ℓ2, ℓ3]) (by simp [h1, h2, h3]) (fun p q hpq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hpq
    rw [h]; simp only [hpq.1, hpq.2.1, hpq.2.2])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  obtain ⟨a, b, c, hab, hac, hbc, rfl, rfl, rfl⟩ : ∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ℓ1 = (fun p => p a) ∧ ℓ2 = (fun p => p b) ∧ ℓ3 = fun p => p c := by
    have key : ∀ {d d' : Fin 3} {ℓ : BF 3}, d ≠ d' → (fun p : Fin 3 → Bool => p d) = ℓ →
        (fun p : Fin 3 → Bool => p d') = ℓ → False := fun hd e e' => hd (lit_inj (e.trans e'.symm))
    rcases hc 0 with e0 | e0 | e0 <;> rcases hc 1 with e1 | e1 | e1 <;>
      rcases hc 2 with e2 | e2 | e2 <;>
      first
        | exact (key (by decide) e0 e1).elim
        | exact (key (by decide) e0 e2).elim
        | exact (key (by decide) e1 e2).elim
        | exact ⟨_, _, _, by decide, by decide, by decide, e0.symm, e1.symm, e2.symm⟩
        | exact ⟨_, _, _, by decide, by decide, by decide, e0.symm, e2.symm, e1.symm⟩
        | exact ⟨_, _, _, by decide, by decide, by decide, e1.symm, e0.symm, e2.symm⟩
        | exact ⟨_, _, _, by decide, by decide, by decide, e1.symm, e2.symm, e0.symm⟩
        | exact ⟨_, _, _, by decide, by decide, by decide, e2.symm, e0.symm, e1.symm⟩
        | exact ⟨_, _, _, by decide, by decide, by decide, e2.symm, e1.symm, e0.symm⟩
  refine R1a hab hac hbc G fun p q _ _ e1 e2 => ?_
  rw [h]
  simp only [e1, e2]

section shapes

variable {i j k : Fin 3}

/-- `MAJ₃` is not `Φ (x_k, Ψ (G (x_i, x_j), e))` for a free leaf `e`. -/
theorem NM4a (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {e : BF 3} (he : IsLeaf e)
    (Φ Ψ G : Bool → Bool → Bool)
    (h : thr 3 2 = fun p => Φ (p k) (Ψ (G (p i) (p j)) (e p))) : False := by
  rcases he with ⟨m, rfl⟩ | rfl | rfl
  · rcases fin3_cases hij hik hjk m with rfl | rfl | rfl
    · refine R1a hik.symm hjk.symm hij (fun a b => Ψ (G a b) a) fun p q _ _ e1 e2 => ?_
      rw [h]; beta_reduce at e2 ⊢; simp only [e1, e2]
    · refine R1a hik.symm hjk.symm hij (fun a b => Ψ (G a b) b) fun p q _ _ e1 e2 => ?_
      rw [h]; beta_reduce at e2 ⊢; simp only [e1, e2]
    · refine R1a hik.symm hjk.symm hij G fun p q _ _ e1 e2 => ?_
      rw [h]; beta_reduce at e2 ⊢; simp only [e1, e2]
  · refine R1a hik.symm hjk.symm hij (fun a b => Ψ (G a b) true) fun p q hp hq e1 e2 => ?_
    rw [h]; beta_reduce at e2 ⊢; simp only [hp, hq, e1, e2]
  · refine R1b hik.symm hjk.symm hij (fun a b => Ψ (G a b) false) fun p q hp hq e1 e2 => ?_
    rw [h]; beta_reduce at e2 ⊢; simp only [hp, hq, e1, e2]

/-- `MAJ₃` is not `Φ (e, Ψ (G (x_i, x_j), x_k))` for a free leaf `e`. -/
theorem NM4b (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {e : BF 3} (he : IsLeaf e)
    (Φ Ψ G : Bool → Bool → Bool)
    (h : thr 3 2 = fun p => Φ (e p) (Ψ (G (p i) (p j)) (p k))) : False := by
  rcases he with ⟨m, rfl⟩ | rfl | rfl
  · rcases fin3_cases hij hik hjk m with rfl | rfl | rfl
    · exact CR hij hik hjk Φ Ψ G fun p => congrFun h p
    · exact CR hij.symm hjk hik Φ Ψ (fun a b => G b a) fun p => congrFun h p
    · refine R1a hik.symm hjk.symm hij G fun p q _ _ e1 e2 => ?_
      rw [h]; beta_reduce at e2 ⊢; simp only [e1, e2]
  · refine R1a hik.symm hjk.symm hij G fun p q hp hq e1 e2 => ?_
    rw [h]; beta_reduce at e2 ⊢; simp only [hp, hq, e1, e2]
  · refine R1b hik.symm hjk.symm hij G fun p q hp hq e1 e2 => ?_
    rw [h]; beta_reduce at e2 ⊢; simp only [hp, hq, e1, e2]

/-- `MAJ₃` is not `Φ (G (x_i, x_j), G₂ (x_k, e))` for a free leaf `e`. -/
theorem NM5a (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {e : BF 3} (he : IsLeaf e)
    (Φ G G2 : Bool → Bool → Bool)
    (h : thr 3 2 = fun p => Φ (G (p i) (p j)) (G2 (p k) (e p))) : False := by
  rcases he with ⟨m, rfl⟩ | rfl | rfl
  · rcases fin3_cases hij hik hjk m with rfl | rfl | rfl
    · exact BR hij hik hjk Φ G G2 fun p => congrFun h p
    · exact BR hij.symm hjk hik Φ (fun a b => G b a) G2 fun p => congrFun h p
    · refine R1a hik.symm hjk.symm hij G fun p q _ _ e1 e2 => ?_
      rw [h]; beta_reduce at e2 ⊢; simp only [e1, e2]
  · refine R1a hik.symm hjk.symm hij G fun p q hp hq e1 e2 => ?_
    rw [h]; beta_reduce at e2 ⊢; simp only [hp, hq, e1, e2]
  · refine R1b hik.symm hjk.symm hij G fun p q hp hq e1 e2 => ?_
    rw [h]; beta_reduce at e2 ⊢; simp only [hp, hq, e1, e2]

/-- `MAJ₃` is not `Φ (ℓ₁, Ψ (G (x_i, x_j), ℓ₄))` for free leaves `ℓ₁, ℓ₄`. -/
theorem NM4 (hij : i ≠ j) {ℓ1 ℓ4 : BF 3} (h1 : IsLeaf ℓ1) (h4 : IsLeaf ℓ4)
    (Φ Ψ G : Bool → Bool → Bool)
    (h : thr 3 2 = fun p => Φ (ℓ1 p) (Ψ (G (p i) (p j)) (ℓ4 p))) : False := by
  obtain ⟨k, hki, hkj⟩ := exists_third (m := 0) i j
  have hc := cover (L := [fun p => p i, fun p => p j, ℓ1, ℓ4])
    (by simp [h1, h4, isLeaf_lit]) (fun p q hpq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hpq
      rw [h]; simp only [hpq.1, hpq.2.1, hpq.2.2.1, hpq.2.2.2]) k
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with e | e | rfl | rfl
  · exact hki (lit_inj e)
  · exact hkj (lit_inj e)
  · exact NM4a hij hki.symm hkj.symm h4 Φ Ψ G h
  · exact NM4b hij hki.symm hkj.symm h1 Φ Ψ G h

/-- `MAJ₃` is not `Φ (G (x_i, x_j), G₂ (ℓ_a, ℓ_b))` for free leaves `ℓ_a, ℓ_b`. -/
theorem NM5 (hij : i ≠ j) {ℓa ℓb : BF 3} (ha : IsLeaf ℓa) (hb : IsLeaf ℓb)
    (Φ G G2 : Bool → Bool → Bool)
    (h : thr 3 2 = fun p => Φ (G (p i) (p j)) (G2 (ℓa p) (ℓb p))) : False := by
  obtain ⟨k, hki, hkj⟩ := exists_third (m := 0) i j
  have hc := cover (L := [fun p => p i, fun p => p j, ℓa, ℓb])
    (by simp [ha, hb, isLeaf_lit]) (fun p q hpq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hpq
      rw [h]; simp only [hpq.1, hpq.2.1, hpq.2.2.1, hpq.2.2.2]) k
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with e | e | rfl | rfl
  · exact hki (lit_inj e)
  · exact hkj (lit_inj e)
  · exact NM5a hij hki.symm hkj.symm hb Φ G G2 h
  · exact NM5a hij hki.symm hkj.symm ha Φ G (fun a b => G2 b a) h

end shapes

/-! ### Wires: free leaves, the class of `g`, the class of `q₂` -/

/-- `w` is a free leaf followed by a unary map (so: trivial, or in the class of `OR₃`/`AND₃`). -/
def LeafW (w : BF 3) : Prop := ∃ (ℓ : BF 3) (φ : Bool → Bool), IsLeaf ℓ ∧ w = fun p => φ (ℓ p)

/-- `w` is `g` followed by a unary map. -/
def ClsW (g w : BF 3) : Prop := ∃ φ : Bool → Bool, w = fun p => φ (g p)

theorem leafW_of_triv {w : BF 3} (h : Triv w) : LeafW w := by
  rcases h with ⟨b, rfl⟩ | ⟨m, b, rfl⟩
  · exact ⟨fun p => p 0, fun _ => b, isLeaf_lit 0, rfl⟩
  · exact ⟨fun p => p m, fun a => xor b a, isLeaf_lit m, rfl⟩

theorem clsW_of_norm {g w : BF 3} (h : norm w = norm g) : ClsW g w := by
  rcases norm_eq_cases h with rfl | rfl
  · exact ⟨id, rfl⟩
  · exact ⟨not, rfl⟩

theorem leafW_of_cls {ℓ w : BF 3} (hℓ : IsLeaf ℓ) (h : ClsW ℓ w) : LeafW w :=
  let ⟨φ, e⟩ := h; ⟨ℓ, φ, hℓ, e⟩

/-- The two possible shapes of the second auxiliary gate: a function of two free leaves, or a
function of `g = G (x, y)` and one free leaf. -/
def Q2shape (x y : Fin 3) (G : Bool → Bool → Bool) (q : BF 3) : Prop :=
  (∃ (ℓa ℓb : BF 3) (G2 : Bool → Bool → Bool), IsLeaf ℓa ∧ IsLeaf ℓb ∧
    q = fun p => G2 (ℓa p) (ℓb p)) ∨
  (∃ (ℓb : BF 3) (G2 : Bool → Bool → Bool), IsLeaf ℓb ∧
    q = fun p => G2 (G (p x) (p y)) (ℓb p))

theorem q2shape_of_wires {x y : Fin 3} {G : Bool → Bool → Bool} {u v : BF 3}
    (hu : LeafW u ∨ ClsW (fun p => G (p x) (p y)) u)
    (hv : LeafW v ∨ ClsW (fun p => G (p x) (p y)) v) (op : Bool → Bool → Bool) :
    Q2shape x y G (fun p => op (u p) (v p)) := by
  rcases hu with ⟨ℓ, φ, hℓ, rfl⟩ | ⟨φ, rfl⟩ <;> rcases hv with ⟨ℓ', φ', hℓ', rfl⟩ | ⟨φ', rfl⟩
  · exact Or.inl ⟨ℓ, ℓ', fun a b => op (φ a) (φ' b), hℓ, hℓ', rfl⟩
  · exact Or.inr ⟨ℓ, fun a b => op (φ b) (φ' a), hℓ, rfl⟩
  · exact Or.inr ⟨ℓ', fun a b => op (φ a) (φ' b), hℓ', rfl⟩
  · exact Or.inr ⟨fun p => p x, fun a _ => op (φ a) (φ' a), isLeaf_lit x, rfl⟩

/-- **`MAJ₃` is not one gate away from the free leaves, `g` and `q₂`.** -/
theorem noMaj {x y : Fin 3} (hxy : x ≠ y) (G : Bool → Bool → Bool) {q : BF 3}
    (hq : Q2shape x y G q) {u v : BF 3}
    (hu : LeafW u ∨ ClsW (fun p => G (p x) (p y)) u ∨ ClsW q u)
    (hv : LeafW v ∨ ClsW (fun p => G (p x) (p y)) v ∨ ClsW q v) (op : Bool → Bool → Bool)
    (h : thr 3 2 = fun p => op (u p) (v p)) : False := by
  have lx := isLeaf_lit x
  have ly := isLeaf_lit y
  rcases hu with ⟨ℓ1, φ1, h1, rfl⟩ | ⟨φ1, rfl⟩ | ⟨φ1, rfl⟩ <;>
    rcases hv with ⟨ℓ2, φ2, h2, rfl⟩ | ⟨φ2, rfl⟩ | ⟨φ2, rfl⟩
  · exact NM2 h1 h2 h2 (fun a b => op (φ1 a) b) (fun a _ => φ2 a) h
  · exact NM2 h1 lx ly (fun a b => op (φ1 a) (φ2 b)) G h
  · rcases hq with ⟨ℓa, ℓb, G2, ha, hb, rfl⟩ | ⟨ℓb, G2, hb, rfl⟩
    · exact NM2 h1 ha hb (fun a b => op (φ1 a) (φ2 b)) G2 h
    · exact NM4 hxy h1 hb (fun a b => op (φ1 a) (φ2 b)) G2 G h
  · exact NM2 h2 lx ly (fun a b => op (φ1 b) (φ2 a)) G h
  · exact NM2 lx lx ly (fun _ b => op (φ1 b) (φ2 b)) G h
  · rcases hq with ⟨ℓa, ℓb, G2, ha, hb, rfl⟩ | ⟨ℓb, G2, hb, rfl⟩
    · exact NM5 hxy ha hb (fun a b => op (φ1 a) (φ2 b)) G G2 h
    · exact NM2 hb lx ly (fun a b => op (φ1 b) (φ2 (G2 b a))) G h
  · rcases hq with ⟨ℓa, ℓb, G2, ha, hb, rfl⟩ | ⟨ℓb, G2, hb, rfl⟩
    · exact NM2 h2 ha hb (fun a b => op (φ1 b) (φ2 a)) G2 h
    · exact NM4 hxy h2 hb (fun a b => op (φ1 b) (φ2 a)) G2 G h
  · rcases hq with ⟨ℓa, ℓb, G2, ha, hb, rfl⟩ | ⟨ℓb, G2, hb, rfl⟩
    · exact NM5 hxy ha hb (fun a b => op (φ1 b) (φ2 a)) G G2 h
    · exact NM2 hb lx ly (fun a b => op (φ1 (G2 b a)) (φ2 b)) G h
  · rcases hq with ⟨ℓa, ℓb, G2, ha, hb, rfl⟩ | ⟨ℓb, G2, hb, rfl⟩
    · exact NM2 ha ha hb (fun _ b => op (φ1 b) (φ2 b)) G2 h
    · exact NM2 hb lx ly (fun a b => op (φ1 (G2 b a)) (φ2 (G2 b a))) G h

/-! ### Six classes for three bits -/

theorem N_ge_of_list {n : ℕ} (S : Finset (BF n)) (l : List (BF n))
    (hl : ∀ f ∈ l, f ∈ S ∧ ¬Triv f) (hnd : (l.map norm).Nodup) : l.length ≤ N S := by
  have sub : (l.map norm).toFinset ⊆ (S.image norm).filter (fun f => ¬Triv f) := by
    intro z hz
    simp only [List.mem_toFinset, List.mem_map] at hz
    obtain ⟨f, hf, rfl⟩ := hz
    simp only [Finset.mem_filter, Finset.mem_image]
    exact ⟨⟨f, (hl f hf).1, rfl⟩, fun h => (hl f hf).2 (triv_norm.1 h)⟩
  have := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup hnd, List.length_map] at this
  exact this

/-- **A straight-line family containing `OR₃`, `MAJ₃`, `AND₃` has at least `6` non-trivial
classes.** -/
theorem sl_three (S : Finset (BF 3)) (hS : SL S)
    (hT : ∀ k, 1 ≤ k → k ≤ 3 → IsWire S (thr 3 k)) : 6 ≤ N S := by
  have t1 : ¬Triv (thr 3 1) := or_not_triv 1
  have t2 : ¬Triv (thr 3 2) := thr2_not_triv 0
  have t3 : ¬Triv (thr 3 3) := and_not_triv 1
  have hor : thr 3 1 ∈ S := (hT 1 le_rfl (by omega)).resolve_left fun h => t1 (atom_triv h)
  have hmaj : thr 3 2 ∈ S :=
    (hT 2 (by omega) (by omega)).resolve_left fun h => t2 (atom_triv h)
  have hand : thr 3 3 ∈ S := (hT 3 (by omega) le_rfl).resolve_left fun h => t3 (atom_triv h)
  have hl1 : IsLeaf (thr 3 1) := Or.inr (Or.inl rfl)
  have hl3 : IsLeaf (thr 3 3) := Or.inr (Or.inr rfl)
  have n13 : norm (thr 3 1) ≠ norm (thr 3 3) := norm_or_ne_and 1
  -- `g`: the first non-trivial gate, a function of two variables
  obtain ⟨S0, op0, u0, v0, -, hu0, hv0, hall0, hg, hgT⟩ :=
    sl_first hS (fun f => ¬Triv f) ⟨_, hor, t1⟩
  have tw : ∀ w, IsWire S0 w → Triv w := by
    rintro w (h | h)
    · exact atom_triv h
    · exact not_not.1 (hall0 w h)
  obtain ⟨x, y, G, hxy, hgeq⟩ := two_var op0 (tw _ hu0) (tw _ hv0) hgT
  rw [hgeq] at hg hgT
  have n1g : norm (thr 3 1) ≠ norm (fun z : Fin 3 → Bool => G (z x) (z y)) := or_ne_g (m := 0) x y G
  have n3g : norm (thr 3 3) ≠ norm (fun z : Fin 3 → Bool => G (z x) (z y)) :=
    and_ne_g (m := 0) x y G
  -- `MAJ₃` is in the class of no wire function
  have majne : ∀ {q : BF 3}, Q2shape x y G q → ∀ {u : BF 3},
      (LeafW u ∨ ClsW (fun p => G (p x) (p y)) u ∨ ClsW q u) → norm (thr 3 2) ≠ norm u := by
    intro q hq u hu e
    rcases norm_eq_cases e with e | e
    · exact noMaj hxy G hq hu hu (fun a _ => a) e
    · exact noMaj hxy G hq hu hu (fun a _ => !a) e
  have gshape : Q2shape x y G (fun p => G (p x) (p y)) :=
    Or.inr ⟨fun p => p x, fun a _ => a, isLeaf_lit x, rfl⟩
  have m1 : norm (thr 3 2) ≠ norm (thr 3 1) := majne gshape (Or.inl ⟨_, id, hl1, rfl⟩)
  have m3 : norm (thr 3 2) ≠ norm (thr 3 3) := majne gshape (Or.inl ⟨_, id, hl3, rfl⟩)
  have mg : norm (thr 3 2) ≠ norm (fun z : Fin 3 → Bool => G (z x) (z y)) :=
    majne gshape (Or.inr (Or.inl ⟨id, rfl⟩))
  -- `q₂`: the first gate that is not free and not in the class of `g`
  obtain ⟨S1, op, u, v, -, hu, hv, hall1, hq2, hq2T, hq21, hq23, hq2g⟩ :=
    sl_first hS (fun f => ¬Triv f ∧ norm f ≠ norm (thr 3 1) ∧ norm f ≠ norm (thr 3 3) ∧
      norm f ≠ norm (fun z : Fin 3 → Bool => G (z x) (z y))) ⟨_, hmaj, t2, m1, m3, mg⟩
  have k1 : ∀ w, IsWire S1 w → LeafW w ∨ ClsW (fun p => G (p x) (p y)) w := by
    intro w hw
    by_cases hwT : Triv w
    · exact Or.inl (leafW_of_triv hwT)
    have hwS : w ∈ S1 := hw.resolve_left fun h => hwT (atom_triv h)
    by_cases e1 : norm w = norm (thr 3 1)
    · exact Or.inl (leafW_of_cls hl1 (clsW_of_norm e1))
    by_cases e3 : norm w = norm (thr 3 3)
    · exact Or.inl (leafW_of_cls hl3 (clsW_of_norm e3))
    by_cases eg : norm w = norm (fun z : Fin 3 → Bool => G (z x) (z y))
    · exact Or.inr (clsW_of_norm eg)
    · exact absurd ⟨hwT, e1, e3, eg⟩ (hall1 w hwS)
  have q2s : Q2shape x y G (fun z => op (u z) (v z)) := q2shape_of_wires (k1 u hu) (k1 v hv) op
  have mq2 : norm (thr 3 2) ≠ norm (fun z => op (u z) (v z)) :=
    majne q2s (Or.inr (Or.inr ⟨id, rfl⟩))
  -- `q₃`: the first gate that is not free and not in the class of `g` or `q₂`
  obtain ⟨S2, op', u', v', -, hu', hv', hall2, hq3, ⟨hq3T, hq31, hq33, hq3g⟩, hq3q⟩ :=
    sl_first hS (fun f => (¬Triv f ∧ norm f ≠ norm (thr 3 1) ∧ norm f ≠ norm (thr 3 3) ∧
      norm f ≠ norm (fun z : Fin 3 → Bool => G (z x) (z y))) ∧
      norm f ≠ norm (fun z => op (u z) (v z))) ⟨_, hmaj, ⟨t2, m1, m3, mg⟩, mq2⟩
  have k2 : ∀ w, IsWire S2 w → LeafW w ∨ ClsW (fun p => G (p x) (p y)) w ∨
      ClsW (fun z => op (u z) (v z)) w := by
    intro w hw
    by_cases hwT : Triv w
    · exact Or.inl (leafW_of_triv hwT)
    have hwS : w ∈ S2 := hw.resolve_left fun h => hwT (atom_triv h)
    by_cases e1 : norm w = norm (thr 3 1)
    · exact Or.inl (leafW_of_cls hl1 (clsW_of_norm e1))
    by_cases e3 : norm w = norm (thr 3 3)
    · exact Or.inl (leafW_of_cls hl3 (clsW_of_norm e3))
    by_cases eg : norm w = norm (fun z : Fin 3 → Bool => G (z x) (z y))
    · exact Or.inr (Or.inl (clsW_of_norm eg))
    by_cases eq : norm w = norm (fun z => op (u z) (v z))
    · exact Or.inr (Or.inr (clsW_of_norm eq))
    · exact absurd ⟨⟨hwT, e1, e3, eg⟩, eq⟩ (hall2 w hwS)
  have mq3 : norm (thr 3 2) ≠ norm (fun z => op' (u' z) (v' z)) := by
    intro e
    rcases norm_eq_cases e with e | e
    · exact noMaj hxy G q2s (k2 _ hu') (k2 _ hv') op' e
    · exact noMaj hxy G q2s (k2 _ hu') (k2 _ hv') (fun a b => !op' a b) e
  -- six distinct non-trivial classes
  have := N_ge_of_list S [thr 3 1, thr 3 2, thr 3 3, fun z => G (z x) (z y),
    fun z => op (u z) (v z), fun z => op' (u' z) (v' z)]
    (by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨hor, t1⟩, ⟨hmaj, t2⟩, ⟨hand, t3⟩, ⟨hg, hgT⟩, ⟨hq2, hq2T⟩, ⟨hq3, hq3T⟩])
    (by
      simp only [List.map, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true]
      exact ⟨⟨m1.symm, n13, n1g, hq21.symm, hq31.symm⟩, ⟨m3, mg, mq2, mq3⟩,
        ⟨n3g, hq23.symm, hq33.symm⟩, ⟨hq2g.symm, hq3g.symm⟩, hq3q.symm⟩)
  simpa using this

end SortVsCheck
