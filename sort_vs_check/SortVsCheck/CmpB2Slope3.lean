module

public import SortVsCheck.CmpB2
public import SortVsCheck.Threshold52

/-!
# One comparison in `B₂`: `3w - 2` gates

Gate elimination on straight-line families (`SL`, `N`), for the class of "chain" functions
(`Ch`): levels that are a single AND/OR with a literal (weight 1) or a pair level
`ite (a' = b') R b'` (weight `ω`).  See `data/core/STATUS_cmp.md`, section
"5(i) slope 3 in Lean, 5(ii) lifting fact".
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

/-! ### Part 1: kills in straight-line families -/

/-- One class dies when a variable some non-trivial member depends on is fixed (any constant). -/
theorem kill_one {m : ℕ} {S : Finset (BF m)} (hS : SL S) (t : Fin m) (c : Bool)
    (hex : ∃ f ∈ S, ¬Triv f ∧ ¬IndepOf t f) :
    N (S.image (precomp (upd t c))) + 1 ≤ N S := by
  obtain ⟨g, hg, hgT, hgP, t2, ht2, hgc⟩ :=
    first_bad hS (IndepOf t) (fun _ _ _ => rfl) indepOf_op hex
  have : t2 = t := by
    by_contra h
    exact ht2 fun z c => upd_ne h c z
  subst this
  have key := drop_set (upd t2 c) (upd_atom t2 c) (S := S) {norm g}
    (by simp only [Finset.mem_singleton, forall_eq]; exact ⟨g, hg, hgT, rfl⟩) ?_
  · simpa using key
  · intro f hf hfK
    simp only [Finset.mem_singleton] at hfK
    rcases hgc c with hT | ⟨h, hh, hhT, hhP, heq⟩
    · exact Or.inl ((triv_congr (cmp_congr _ hfK)).2 hT)
    · refine Or.inr ⟨h, hh, hhT, ?_, heq.trans (cmp_congr _ hfK).symm⟩
      simp only [Finset.mem_singleton]
      exact fun e => hgP (closed_norm indepOf_op e hhP)

theorem fac_gate {m : ℕ} (x y : Fin m) (G : Bool → Bool → Bool) :
    Fac x y G (fun z : Fin m → Bool => G (z x) (z y)) := fun _ _ _ h => h

/-- Two classes die when `x := c` and the first non-factoring gate reads the literal of `x`. -/
theorem two_kill_core {m : ℕ} {S : Finset (BF m)} (x y : Fin m) (hxy : x ≠ y)
    (G : Bool → Bool → Bool) (hg : (fun z => G (z x) (z y)) ∈ S)
    (hgT : ¬Triv (fun z : Fin m → Bool => G (z x) (z y)))
    {S1 : Finset (BF m)} (hS1 : S1 ⊆ S) (hall : ∀ f ∈ S1, Triv f ∨ Fac x y G f)
    (op : Bool → Bool → Bool) (b : Bool) (v : BF m) (hv : IsWire S1 v)
    (hgs : (fun z => op (xor b (z x)) (v z)) ∈ S)
    (hgsT : ¬Triv (fun z => op (xor b (z x)) (v z)))
    (hgsF : ¬Fac x y G (fun z => op (xor b (z x)) (v z))) (c : Bool) :
    N (S.image (precomp (upd x c))) + 2 ≤ N S := by
  set g : BF m := fun z => G (z x) (z y) with hgdef
  set gs : BF m := fun z => op (xor b (z x)) (v z) with hgsdef
  have hne : norm g ≠ norm gs := fun e => hgsF (fac_of_norm_eq e (fac_gate x y G))
  have tg : Triv (precomp (upd x c) g) := by
    have e : precomp (upd x c) g = fun z => G c (z y) := by
      funext z; simp [precomp, hgdef, upd, Function.update_of_ne hxy.symm]
    rw [e]; exact triv_comp (G c) (triv_proj y)
  have key := drop_set (upd x c) (upd_atom x c) (S := S) {norm g, norm gs} ?_ ?_
  · rwa [Finset.card_pair hne] at key
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact ⟨g, hg, hgT, rfl⟩
    · exact ⟨gs, hgs, hgsT, rfl⟩
  · intro f hf hfK
    simp only [Finset.mem_insert, Finset.mem_singleton] at hfK
    rcases hfK with e | e
    · exact Or.inl ((triv_congr (cmp_congr _ e)).2 tg)
    · have e2 : precomp (upd x c) gs = fun z => op (xor b c) (precomp (upd x c) v z) := by
        funext z; simp [precomp, hgsdef, upd]
      have hres : Triv (precomp (upd x c) gs) ∨ ∃ h ∈ S, ¬Triv h ∧
          norm h ∉ ({norm g, norm gs} : Finset (BF m)) ∧
          norm (precomp (upd x c) h) = norm (precomp (upd x c) gs) := by
        rw [e2]
        rcases comp_bool (op (xor b c)) (precomp (upd x c) v) with h | h
        · exact Or.inl (Or.inl h)
        · by_cases hT : Triv v
          · exact Or.inl ((triv_congr h).2 (triv_cmp _ (upd_atom x c) hT))
          · have hvS1 : v ∈ S1 := hv.resolve_left fun ha => hT (atom_triv ha)
            have hvF : Fac x y G v := (hall v hvS1).resolve_left hT
            by_cases hvg : norm v = norm g
            · exact Or.inl ((triv_congr h).2 ((triv_congr (cmp_congr _ hvg)).2 tg))
            · refine Or.inr ⟨v, hS1 hvS1, hT, ?_, h.symm⟩
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hvg, fun e' => hgsF (fac_of_norm_eq e' hvF)⟩
      rcases hres with hT | ⟨h, hh, hhT, hhK, heq⟩
      · exact Or.inl ((triv_congr (cmp_congr _ e)).2 hT)
      · exact Or.inr ⟨h, hh, hhT, hhK, heq.trans (cmp_congr _ e).symm⟩

/-- **First gate dichotomy.**  If `f ∈ S` is non-trivial, the first non-trivial gate reads two
variables `x ≠ y` and has the form `G (z x) (z y)`; then either fixing `x` (or `y`) to any constant
kills two classes, or every non-trivial member factors through `G (z x) (z y)`. -/
theorem dichotomy {m : ℕ} {S : Finset (BF m)} (hS : SL S) {f : BF m} (hf : f ∈ S)
    (hfT : ¬Triv f) :
    ∃ x y : Fin m, x ≠ y ∧ ∃ G : Bool → Bool → Bool,
      (fun z : Fin m → Bool => G (z x) (z y)) ∈ S ∧
      ¬Triv (fun z : Fin m → Bool => G (z x) (z y)) ∧
      ((∃ t, (t = x ∨ t = y) ∧ ∀ c, N (S.image (precomp (upd t c))) + 2 ≤ N S) ∨
        ∀ h ∈ S, ¬Triv h → Fac x y G h) := by
  obtain ⟨S0, op0, u0, v0, -, hu0, hv0, hall0, hg, hgT⟩ :=
    sl_first hS (fun f => ¬Triv f) ⟨f, hf, hfT⟩
  have tw : ∀ w, IsWire S0 w → Triv w := by
    rintro w (h | h)
    · exact atom_triv h
    · exact not_not.1 (hall0 w h)
  obtain ⟨x, y, G, hxy, hgeq⟩ := two_var op0 (tw _ hu0) (tw _ hv0) hgT
  rw [hgeq] at hg hgT
  refine ⟨x, y, hxy, G, hg, hgT, ?_⟩
  by_cases hall : ∀ h ∈ S, ¬Triv h → Fac x y G h
  · exact Or.inr hall
  left
  push Not at hall
  obtain ⟨h0, hh0, hh0T, hh0F⟩ := hall
  obtain ⟨S1, op, u, v, hS1, hu, hv, hall1, hgs, hgsT, hgsF⟩ :=
    sl_first hS (fun f => ¬Triv f ∧ ¬Fac x y G f) ⟨h0, hh0, hh0T, hh0F⟩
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
  have main : ∀ (op' : Bool → Bool → Bool) (w t : BF m), IsWire S1 t →
      (∃ b, w = (fun z => xor b (z x)) ∨ w = fun z => xor b (z y)) →
      (fun z => op' (w z) (t z)) ∈ S → ¬Triv (fun z => op' (w z) (t z)) →
      ¬Fac x y G (fun z => op' (w z) (t z)) →
      ∃ t', (t' = x ∨ t' = y) ∧ ∀ c, N (S.image (precomp (upd t' c))) + 2 ≤ N S := by
    rintro op' w t ht ⟨b, rfl | rfl⟩ hm hTm hFm
    · exact ⟨x, Or.inl rfl, two_kill_core x y hxy G hg hgT hS1 hall op' b t ht hm hTm hFm⟩
    · exact ⟨y, Or.inr rfl, two_kill_core y x hxy.symm (fun a b => G b a) hg hgT hS1
        (fun f hf => (hall f hf).imp id fac_symm.2) op' b t ht hm hTm
        (fun h => hFm (fac_symm.1 h))⟩
  rcases wc u hu with hFu | hu'
  · rcases wc v hv with hFv | hv'
    · exact absurd (fac_op op hFu hFv) hgsF
    · exact main (fun a b => op b a) v u hu hv' hgs hgsT hgsF
  · exact main op u v hv hu' hgs hgsT hgsF

/-! ### Part 2: chain functions -/

/-- `f` is constant. -/
def Cst {m : ℕ} (f : BF m) : Prop := ∃ b, f = fun _ => b

/-- Fix the variable `x` to `c` (the function keeps its arity and ignores `x`). -/
abbrev fixv {m : ℕ} (x : Fin m) (c : Bool) (f : BF m) : BF m := precomp (upd x c) f

theorem indepSet_congr {m : ℕ} {R : BF m} (s : Finset (Fin m)) :
    (∀ q ∈ s, IndepOf q R) → ∀ w w' : Fin m → Bool, (∀ q, q ∉ s → w q = w' q) → R w = R w' := by
  induction s using Finset.induction_on with
  | empty =>
    intro _ w w' h
    have : w = w' := funext fun q => h q (by simp)
    rw [this]
  | insert q s hq ih =>
    intro hs w w' h
    have h1 : R (upd q (w' q) w) = R w := hs q (Finset.mem_insert_self _ _) w (w' q)
    rw [← h1]
    refine ih (fun p hp => hs p (Finset.mem_insert_of_mem hp)) _ _ ?_
    intro p hp
    by_cases hpq : p = q
    · subst hpq; simp [upd]
    · rw [upd_ne hpq]; exact h p (by simp [hpq, hp])

theorem exists_dep {m : ℕ} {R : BF m} (h : ¬Cst R) : ∃ q, ¬IndepOf q R := by
  by_contra hq
  push Not at hq
  apply h
  exact ⟨R (fun _ => false), funext fun w =>
    indepSet_congr Finset.univ (fun q _ => hq q) w (fun _ => false) (by simp)⟩

theorem indep_fixv {m : ℕ} {R : BF m} {a x : Fin m} (hax : a ≠ x) (c : Bool)
    (h : IndepOf a R) : IndepOf a (fixv x c R) := by
  intro z d
  change R (upd x c (upd a d z)) = R (upd x c z)
  have : upd x c (upd a d z) = upd a d (upd x c z) := by
    funext p
    by_cases hp : p = x
    · subst hp; simp [upd, Function.update_of_ne hax.symm]
    · by_cases hpa : p = a
      · subst hpa; simp [upd, Function.update_of_ne hp]
      · simp [upd, Function.update_of_ne hp, Function.update_of_ne hpa]
  rw [this]; exact h _ d

theorem indep_self_fixv {m : ℕ} {R : BF m} {x : Fin m} (c : Bool) (h : IndepOf x R) :
    fixv x c R = R := by
  funext z
  change R (upd x c z) = R z
  exact h z c

/-- A literal. -/
def litv {m : ℕ} (x : Fin m) (b : Bool) : BF m := fun z => xor b (z x)

/-- Single level: `ℓ ∘ R` with `ℓ = b ⊕ x`, an AND (`d = true`) or an OR (`d = false`):
`if ℓ = d then R else ℓ`. -/
def sgl {m : ℕ} (x : Fin m) (b d : Bool) (R : BF m) : BF m :=
  fun z => if xor b (z x) = d then R z else xor b (z x)

/-- Pair level: `if a' = b' then R else b'` with `a' = pa ⊕ a`, `b' = pb ⊕ b` (this is
`[a' < b'] ∨ ([a' = b'] ∧ R)`). -/
def prl {m : ℕ} (a b : Fin m) (pa pb : Bool) (R : BF m) : BF m :=
  fun z => if xor pa (z a) = xor pb (z b) then R z else xor pb (z b)

theorem updC_comm {m : ℕ} {x q : Fin m} (h : x ≠ q) (c d : Bool) (z : Fin m → Bool) :
    upd x c (upd q d z) = upd q d (upd x c z) := by
  unfold upd
  exact Function.update_comm h.symm d c z

theorem updC_idem {m : ℕ} (x : Fin m) (c d : Bool) (z : Fin m → Bool) :
    upd x c (upd x d z) = upd x c z := Function.update_idem _ _ _

theorem sgl_fix_self {m : ℕ} {x : Fin m} {R : BF m} (hI : IndepOf x R) (b d : Bool) :
    fixv x (xor b d) (sgl x b d R) = R := by
  funext z
  change sgl x b d R (upd x (xor b d) z) = R z
  have := hI z (xor b d)
  simp only [sgl, upd_same, this]
  cases b <;> cases d <;> simp

theorem sgl_fix_other {m : ℕ} {x y : Fin m} (hxy : x ≠ y) (c b d : Bool) (R : BF m) :
    fixv x c (sgl y b d R) = sgl y b d (fixv x c R) := by
  funext z
  simp only [sgl, precomp, upd_ne hxy.symm]

theorem prl_fix_a {m : ℕ} {a b : Fin m} (hab : a ≠ b) {R : BF m} (hI : IndepOf a R)
    (pa pb c : Bool) : fixv a c (prl a b pa pb R) = sgl b pb (xor pa c) R := by
  funext z
  have := hI z c
  change prl a b pa pb R (upd a c z) = sgl b pb (xor pa c) R z
  simp only [prl, sgl, upd_same, upd_ne hab.symm, this]
  cases hz : z b <;> cases pa <;> cases pb <;> cases c <;> simp

theorem prl_fix_b {m : ℕ} {a b : Fin m} (hab : a ≠ b) {R : BF m} (hI : IndepOf b R)
    (pa pb c : Bool) : fixv b c (prl a b pa pb R) = sgl a (!pa) (!(xor pb c)) R := by
  funext z
  have := hI z c
  change prl a b pa pb R (upd b c z) = sgl a (!pa) (!(xor pb c)) R z
  simp only [prl, sgl, upd_same, upd_ne hab, this]
  cases hz : z a <;> cases pa <;> cases pb <;> cases c <;> simp

theorem prl_fix_other {m : ℕ} {a b x : Fin m} (hxa : x ≠ a) (hxb : x ≠ b) (c : Bool)
    (pa pb : Bool) (R : BF m) :
    fixv x c (prl a b pa pb R) = prl a b pa pb (fixv x c R) := by
  funext z
  simp only [prl, precomp, upd_ne hxa.symm, upd_ne hxb.symm]

theorem prl_cst {m : ℕ} {a b : Fin m} (pa pb k : Bool) :
    prl a b pa pb (fun _ => k) = sgl a (!pa) (!k) (litv b pb) := by
  funext z
  simp only [prl, sgl, litv]
  cases hz : z a <;> cases hw : z b <;> cases pa <;> cases pb <;> cases k <;> simp

theorem exists_val {m : ℕ} {R : BF m} (h : ¬Cst R) (d : Bool) : ∃ z, R z = d := by
  by_contra hh
  push Not at hh
  exact h ⟨!d, funext fun z => by
    have := hh z
    cases hR : R z <;> cases d <;> simp_all⟩

theorem sgl_not_triv {m : ℕ} {x : Fin m} {R : BF m} (hC : ¬Cst R) (hI : IndepOf x R)
    (b d : Bool) : ¬Triv (sgl x b d R) := by
  intro hT
  obtain ⟨q, hq⟩ := exists_dep hC
  have hxq : x ≠ q := fun e => hq (e ▸ hI)
  obtain ⟨z0, hz0⟩ := exists_val hC d
  have hR' : ∀ c z, R (upd x c z) = R z := fun c z => hI z c
  unfold IndepOf at hq
  push Not at hq
  obtain ⟨z, c', hzc⟩ := hq
  refine triv_dep_unique hT hxq (z := upd x (xor b d) z0) (c := xor b (!d)) (z' := upd x (xor b d) z)
    (c' := c') ?_ ?_
  · simp only [sgl, upd_same, hR', hz0]
    cases b <;> cases d <;> simp
  · simp only [sgl, upd_same, upd_ne hxq, hR']
    rw [← updC_comm hxq, hR']
    cases b <;> cases d <;> simp [hzc]

theorem prl_not_triv {m : ℕ} {a b : Fin m} (hab : a ≠ b) {R : BF m} (hC : ¬Cst R)
    (hIa : IndepOf a R) (hIb : IndepOf b R) (pa pb : Bool) : ¬Triv (prl a b pa pb R) := by
  intro hT
  obtain ⟨z1, hz1⟩ := exists_val hC true
  obtain ⟨z2, hz2⟩ := exists_val hC false
  have key : ∀ z0 : Fin m → Bool, R (upd a pa (upd b pb z0)) = R z0 := by
    intro z0
    refine indepSet_congr {a, b} ?_ _ _ ?_
    · intro q hq
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact hIa
      · rw [Finset.mem_singleton.1 hq]; exact hIb
    · intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      rw [upd_ne hq.1, upd_ne hq.2]
  refine triv_dep_unique hT hab (z := upd a pa (upd b pb z1)) (c := !pa)
    (z' := upd a pa (upd b pb z2)) (c' := !pb) ?_ ?_
  · simp only [prl, upd_same, upd_ne hab.symm, key, hz1]
    cases pa <;> cases pb <;> simp
  · simp only [prl, upd_same, upd_ne hab, upd_ne hab.symm, key, hz2]
    cases pa <;> cases pb <;> simp

/-- Chain functions: `Ch ω f n s` says `f` is built from a literal by `s` single levels and
pair levels of weight `ω`; `n` is the total weight. -/
inductive Ch (ω : ℕ) {m : ℕ} : BF m → ℕ → ℕ → Prop
  | triv {f : BF m} : Triv f → Ch ω f 0 0
  | single {x : Fin m} {b d : Bool} {R : BF m} {n s : ℕ} :
      ¬Cst R → IndepOf x R → Ch ω R n s → Ch ω (sgl x b d R) (n + 1) (s + 1)
  | pair {a b : Fin m} {pa pb : Bool} {R : BF m} {n s : ℕ} :
      a ≠ b → ¬Cst R → IndepOf a R → IndepOf b R → Ch ω R n s →
      Ch ω (prl a b pa pb R) (n + ω) s

theorem Ch.not_triv {ω : ℕ} (hω : 1 ≤ ω) {m : ℕ} {f : BF m} {n s : ℕ} (h : Ch ω f n s)
    (hn : 1 ≤ n) : ¬Triv f := by
  cases h with
  | triv _ => omega
  | single hC hI _ => exact sgl_not_triv hC hI _ _
  | pair hab hC hIa hIb _ => exact prl_not_triv hab hC hIa hIb _ _

theorem Ch.zero_triv {ω : ℕ} (hω : 1 ≤ ω) {m : ℕ} {f : BF m} {n s : ℕ} (h : Ch ω f n s)
    (hn : n = 0) : Triv f := by
  cases h with
  | triv h => exact h
  | single _ _ _ => omega
  | pair _ _ _ _ _ => omega

theorem triv_fixv_cst {m : ℕ} {f : BF m} (hT : Triv f) (x : Fin m) (c : Bool)
    (h : Cst (fixv x c f)) : ∀ c', Cst (fixv x c' f) := by
  intro c'
  rcases hT with ⟨k, rfl⟩ | ⟨q, k, rfl⟩
  · exact ⟨k, rfl⟩
  · by_cases hq : q = x
    · subst hq
      exact ⟨xor k c', by funext z; simp [precomp, upd_same]⟩
    · exfalso
      obtain ⟨k', hk'⟩ := h
      have h1 := congrFun hk' (fun _ => false)
      have h2 := congrFun hk' (fun _ => true)
      simp only [precomp, upd_ne hq] at h1 h2
      cases k <;> simp_all

theorem triv_of_cst_all {m : ℕ} {R : BF m} (x : Fin m) (hall : ∀ c', Cst (fixv x c' R)) :
    Triv R := by
  choose k hk using hall
  have : R = fun z => k (z x) := by
    funext z
    have h1 := congrFun (hk (z x)) z
    have h2 : upd x (z x) z = z := upd_eq_self rfl
    simpa [precomp, h2] using h1
  rw [this]
  exact triv_comp k (triv_proj x)

theorem Ch.cst_all {ω : ℕ} (hω : 1 ≤ ω) {m : ℕ} {R : BF m} {n s : ℕ} (h : Ch ω R n s)
    (x : Fin m) (hall : ∀ c', Cst (fixv x c' R)) : n = 0 := by
  by_contra hn
  exact h.not_triv hω (by omega) (triv_of_cst_all x hall)

theorem Ch.restrict {ω : ℕ} (hω : 2 ≤ ω) {m : ℕ} (v : Fin m) {f : BF m} {n s : ℕ}
    (h : Ch ω f n s) :
    ∃ c n' s', Ch ω (fixv v c f) n' s' ∧ n ≤ n' + (ω - 1) ∧
      (Cst (fixv v c f) → ∀ c', Cst (fixv v c' f)) := by
  induction h with
  | triv hT =>
    exact ⟨false, 0, 0, Ch.triv (triv_cmp _ (upd_atom v false) hT), by omega,
      triv_fixv_cst hT v false⟩
  | @single y b d R n s hC hI h' ih =>
    by_cases hvy : v = y
    · subst hvy
      refine ⟨xor b d, n, s, ?_, by omega, ?_⟩
      · rw [sgl_fix_self hI]; exact h'
      · rw [sgl_fix_self hI]; exact fun h => absurd h hC
    · obtain ⟨c, n', s', h1, h2, h3⟩ := ih
      by_cases hCst : Cst (fixv v c R)
      · have hall := h3 hCst
        have hn0 : n = 0 := h'.cst_all (by omega) v hall
        have hRT : Triv R := triv_of_cst_all v hall
        obtain ⟨z0, hz0⟩ := exists_val hC d
        have e1 : fixv v (z0 v) R = fun _ => d := by
          obtain ⟨k, hk⟩ := hall (z0 v)
          have h2 := congrFun hk z0
          have h3 : upd v (z0 v) z0 = z0 := upd_eq_self rfl
          simp only [precomp, h3, hz0] at h2
          rw [hk, h2]
        refine ⟨z0 v, 0, 0, ?_, by omega, ?_⟩
        · have : fixv v (z0 v) (sgl y b d R) = litv y b := by
            rw [sgl_fix_other hvy, e1]
            funext z
            simp only [sgl, litv]
            cases hz : (xor b (z y)) <;> cases d <;> simp
          rw [this]
          exact Ch.triv (Or.inr ⟨y, b, rfl⟩)
        · intro hc
          exfalso
          have : fixv v (z0 v) (sgl y b d R) = litv y b := by
            rw [sgl_fix_other hvy, e1]
            funext z
            simp only [sgl, litv]
            cases hz : (xor b (z y)) <;> cases d <;> simp
          rw [this] at hc
          obtain ⟨k, hk⟩ := hc
          have h1 := congrFun hk (fun _ => false)
          have h2 := congrFun hk (fun _ => true)
          simp only [litv] at h1 h2
          cases b <;> simp_all
      · refine ⟨c, n' + 1, s' + 1, ?_, by omega, ?_⟩
        · rw [sgl_fix_other hvy]
          exact Ch.single hCst (indep_fixv (Ne.symm hvy) c hI) h1
        · intro hc
          exfalso
          have hh : Ch ω (fixv v c (sgl y b d R)) (n' + 1) (s' + 1) := by
            rw [sgl_fix_other hvy]
            exact Ch.single hCst (indep_fixv (Ne.symm hvy) c hI) h1
          exact hh.not_triv (by omega) (by omega) (Or.inl hc)
  | @pair a b pa pb R n s hab hC hIa hIb h' ih =>
    by_cases hva : v = a
    · subst hva
      refine ⟨false, n + 1, s + 1, ?_, by omega, ?_⟩
      · rw [prl_fix_a hab hIa]; exact Ch.single hC hIb h'
      · intro hc
        exact absurd (Or.inl hc) (by rw [prl_fix_a hab hIa]; exact sgl_not_triv hC hIb _ _)
    by_cases hvb : v = b
    · subst hvb
      refine ⟨false, n + 1, s + 1, ?_, by omega, ?_⟩
      · rw [prl_fix_b hab hIb]; exact Ch.single hC hIa h'
      · intro hc
        exact absurd (Or.inl hc) (by rw [prl_fix_b hab hIb]; exact sgl_not_triv hC hIa _ _)
    obtain ⟨c, n', s', h1, h2, h3⟩ := ih
    by_cases hCst : Cst (fixv v c R)
    · have hall := h3 hCst
      have hn0 : n = 0 := h'.cst_all (by omega) v hall
      obtain ⟨k, hk⟩ := hCst
      have e : fixv v c (prl a b pa pb R) = sgl a (!pa) (!k) (litv b pb) := by
        rw [prl_fix_other hva hvb, hk]; exact prl_cst pa pb k
      have hC' : ¬Cst (litv b pb) := by
        rintro ⟨k', hk'⟩
        have h1 := congrFun hk' (fun _ => false)
        have h2 := congrFun hk' (fun _ => true)
        simp only [litv] at h1 h2
        cases pb <;> simp_all
      have hI' : IndepOf a (litv b pb) := by
        intro z c'; simp [litv, upd_ne hab.symm]
      refine ⟨c, 1, 1, ?_, by omega, ?_⟩
      · rw [e]; exact Ch.single hC' hI' (Ch.triv (Or.inr ⟨b, pb, rfl⟩))
      · intro hc
        rw [e] at hc
        exact absurd (Or.inl hc) (sgl_not_triv hC' hI' _ _)
    · refine ⟨c, n' + ω, s', ?_, by omega, ?_⟩
      · rw [prl_fix_other hva hvb]
        exact Ch.pair hab hCst (indep_fixv (Ne.symm hva) c hIa)
          (indep_fixv (Ne.symm hvb) c hIb) h1
      · intro hc
        exfalso
        have hh : Ch ω (fixv v c (prl a b pa pb R)) (n' + ω) s' := by
          rw [prl_fix_other hva hvb]
          exact Ch.pair hab hCst (indep_fixv (Ne.symm hva) c hIa)
            (indep_fixv (Ne.symm hvb) c hIb) h1
        exact hh.not_triv (by omega) (by omega) (Or.inl hc)

theorem sgl_dep_self {m : ℕ} {x : Fin m} {R : BF m} (hC : ¬Cst R) (hI : IndepOf x R)
    (b d : Bool) : ¬IndepOf x (sgl x b d R) := by
  intro hI'
  obtain ⟨z0, hz0⟩ := exists_val hC d
  have hR' : ∀ c z, R (upd x c z) = R z := fun c z => hI z c
  have := hI' (upd x (xor b d) z0) (xor b (!d))
  simp only [sgl, upd_same, hR', hz0] at this
  cases b <;> cases d <;> simp at this

theorem indep2_congr {m : ℕ} {a b : Fin m} {R : BF m} (hIa : IndepOf a R) (hIb : IndepOf b R)
    (w w' : Fin m → Bool) (h : ∀ q, q ≠ a → q ≠ b → w q = w' q) : R w = R w' := by
  refine indepSet_congr {a, b} ?_ w w' ?_
  · intro q hq
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact hIa
    · rw [Finset.mem_singleton.1 hq]; exact hIb
  · intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    exact h q hq.1 hq.2

theorem prl_dep_other {m : ℕ} {a b x : Fin m} (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b)
    {R : BF m} (hIa : IndepOf a R) (hIb : IndepOf b R) (pa pb : Bool) (hx : ¬IndepOf x R) :
    ¬IndepOf x (prl a b pa pb R) := by
  intro hI'
  unfold IndepOf at hx
  push Not at hx
  obtain ⟨z, c, hzc⟩ := hx
  have := hI' (upd a pa (upd b pb z)) c
  have e1 : R (upd x c (upd a pa (upd b pb z))) = R (upd x c z) := by
    refine indep2_congr hIa hIb _ _ ?_
    intro q hqa hqb
    by_cases hq : q = x
    · subst hq; simp
    · simp [upd_ne hq, upd_ne hqa, upd_ne hqb]
  have e2 : R (upd a pa (upd b pb z)) = R z := by
    refine indep2_congr hIa hIb _ _ ?_
    intro q hqa hqb
    simp [upd_ne hqa, upd_ne hqb]
  simp only [prl, upd_ne hxa.symm, upd_ne hxb.symm, upd_same, upd_ne hab.symm, Bool.xor_self,
    if_true, e1, e2] at this
  exact hzc this

theorem Ch.remove_single {ω : ℕ} (hω : 1 ≤ ω) {m : ℕ} {f : BF m} {n s : ℕ} (h : Ch ω f n s)
    (hs : 1 ≤ s) :
    ∃ x c n' s', ¬IndepOf x f ∧ Ch ω (fixv x c f) n' s' ∧ n' + 1 = n ∧ ¬Cst (fixv x c f) := by
  induction h with
  | triv _ => omega
  | @single y b d R n s hC hI h' ih =>
    refine ⟨y, xor b d, n, s, sgl_dep_self hC hI b d, ?_, rfl, ?_⟩
    · rw [sgl_fix_self hI]; exact h'
    · rw [sgl_fix_self hI]; exact hC
  | @pair a b pa pb R n s hab hC hIa hIb h' ih =>
    obtain ⟨x, c, n', s', hdep, h1, hn, hnc⟩ := ih hs
    have hxa : x ≠ a := fun e => hdep (e ▸ hIa)
    have hxb : x ≠ b := fun e => hdep (e ▸ hIb)
    have hh : Ch ω (fixv x c (prl a b pa pb R)) (n' + ω) s' := by
      rw [prl_fix_other hxa hxb]
      exact Ch.pair hab hnc (indep_fixv (Ne.symm hxa) c hIa) (indep_fixv (Ne.symm hxb) c hIb) h1
    refine ⟨x, c, n' + ω, s', prl_dep_other hab hxa hxb hIa hIb pa pb hdep, hh, by omega, ?_⟩
    exact fun hc => hh.not_triv (by omega) (by omega) (Or.inl hc)

/-! ### Three subfunctions on a pair -/

/-- The subfunctions of `f` at the two points `p`, `q` of the pair `(x, y)` differ. -/
def Sub {m : ℕ} (f : BF m) (x y : Fin m) (p q : Bool × Bool) : Prop :=
  ∃ z, f (upd x p.1 (upd y p.2 z)) ≠ f (upd x q.1 (upd y q.2 z))

/-- `f` has three pairwise different subfunctions on the pair `(x, y)`. -/
def ThreeSub {m : ℕ} (f : BF m) (x y : Fin m) : Prop :=
  ∃ p1 p2 p3, Sub f x y p1 p2 ∧ Sub f x y p1 p3 ∧ Sub f x y p2 p3

theorem not_fac_of_threeSub {m : ℕ} {f : BF m} {x y : Fin m} (hxy : x ≠ y)
    (G : Bool → Bool → Bool) (h : ThreeSub f x y) : ¬Fac x y G f := by
  obtain ⟨p1, p2, p3, ⟨z12, h12⟩, ⟨z13, h13⟩, ⟨z23, h23⟩⟩ := h
  intro hF
  have key : ∀ (p q : Bool × Bool) (z : Fin m → Bool), G p.1 p.2 = G q.1 q.2 →
      f (upd x p.1 (upd y p.2 z)) = f (upd x q.1 (upd y q.2 z)) := by
    intro p q z hG
    apply hF
    · intro i hix hiy; simp [upd_ne hix, upd_ne hiy]
    · simpa [upd_same, upd_ne hxy.symm] using hG
  have : G p1.1 p1.2 = G p2.1 p2.2 ∨ G p1.1 p1.2 = G p3.1 p3.2 ∨
      G p2.1 p2.2 = G p3.1 p3.2 := by
    cases G p1.1 p1.2 <;> cases G p2.1 p2.2 <;> cases G p3.1 p3.2 <;> simp
  rcases this with e | e | e
  · exact h12 (key _ _ _ e)
  · exact h13 (key _ _ _ e)
  · exact h23 (key _ _ _ e)

theorem threeSub_symm {m : ℕ} {f : BF m} {x y : Fin m} (hxy : x ≠ y) (h : ThreeSub f x y) :
    ThreeSub f y x := by
  have e : ∀ (p : Bool × Bool) (z : Fin m → Bool),
      f (upd y p.swap.1 (upd x p.swap.2 z)) = f (upd x p.1 (upd y p.2 z)) := by
    intro p z
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [updC_comm hxy]
  have hs : ∀ p q, Sub f x y p q → Sub f y x p.swap q.swap := by
    rintro p q ⟨z, hz⟩
    exact ⟨z, by rw [e, e]; exact hz⟩
  obtain ⟨p1, p2, p3, h12, h13, h23⟩ := h
  exact ⟨p1.swap, p2.swap, p3.swap, hs _ _ h12, hs _ _ h13, hs _ _ h23⟩

theorem prl_swap {m : ℕ} (a b : Fin m) (pa pb : Bool) (R : BF m) :
    prl a b pa pb R = prl b a (!pb) (!pa) R := by
  funext z
  simp only [prl]
  cases z a <;> cases z b <;> cases pa <;> cases pb <;> simp

theorem prl_indep_other {m : ℕ} {a b x : Fin m} (hxa : x ≠ a) (hxb : x ≠ b) {R : BF m}
    (hI : IndepOf x R) (pa pb : Bool) : IndepOf x (prl a b pa pb R) := by
  intro z c
  simp only [prl, upd_ne hxa.symm, upd_ne hxb.symm, hI z c]

theorem prl_ab_val {m : ℕ} {a b : Fin m} (hab : a ≠ b) {R : BF m} (hIa : IndepOf a R)
    (hIb : IndepOf b R) (pa pb α β : Bool) (z : Fin m → Bool) :
    prl a b pa pb R (upd a α (upd b β z)) =
      if xor pa α = xor pb β then R z else xor pb β := by
  have : R (upd a α (upd b β z)) = R z := by
    refine indep2_congr hIa hIb _ _ ?_
    intro q hqa hqb
    simp [upd_ne hqa, upd_ne hqb]
  simp only [prl, upd_same, upd_ne hab.symm, this]

theorem threeSub_ab {m : ℕ} {a b : Fin m} (hab : a ≠ b) {R : BF m} (hC : ¬Cst R)
    (hIa : IndepOf a R) (hIb : IndepOf b R) (pa pb : Bool) :
    ThreeSub (prl a b pa pb R) a b := by
  obtain ⟨z1, hz1⟩ := exists_val hC true
  obtain ⟨z2, hz2⟩ := exists_val hC false
  refine ⟨(pa, pb), (pa, !pb), (!pa, pb), ⟨z2, ?_⟩, ⟨z1, ?_⟩, ⟨z1, ?_⟩⟩
  · simp only [prl_ab_val hab hIa hIb, hz2]
    cases pa <;> cases pb <;> simp
  · simp only [prl_ab_val hab hIa hIb, hz1]
    cases pa <;> cases pb <;> simp
  · simp only [prl_ab_val hab hIa hIb]
    cases pa <;> cases pb <;> simp

theorem exists_flip {m : ℕ} {R : BF m} {y : Fin m} (h : ¬IndepOf y R) :
    ∃ z0, R (upd y false z0) ≠ R (upd y true z0) := by
  unfold IndepOf at h
  push Not at h
  obtain ⟨z, c, hzc⟩ := h
  have hz : upd y (z y) z = z := upd_eq_self rfl
  have hRz : R z = R (upd y (z y) z) := by rw [hz]
  refine ⟨z, ?_⟩
  cases c <;> cases hzy : z y <;> rw [hzy] at hRz
  · exact absurd hRz.symm hzc
  · rw [hRz] at hzc; exact hzc
  · rw [hRz] at hzc; exact hzc.symm
  · exact absurd hRz.symm hzc

theorem prl_ay_val {m : ℕ} {a b y : Fin m} (hab : a ≠ b) (hya : y ≠ a) (hyb : y ≠ b) {R : BF m}
    (hIa : IndepOf a R) (hIb : IndepOf b R) (pa pb α β t : Bool) (z0 : Fin m → Bool) :
    prl a b pa pb R (upd a α (upd y β (upd b (xor pb t) z0))) =
      if xor pa α = t then R (upd y β z0) else t := by
  have hR : R (upd a α (upd y β (upd b (xor pb t) z0))) = R (upd y β z0) := by
    refine indep2_congr hIa hIb _ _ ?_
    intro q hqa hqb
    by_cases hq : q = y
    · subst hq; simp [upd_ne hqa]
    · simp [upd_ne hqa, upd_ne hq, upd_ne hqb]
  simp only [prl, upd_same, upd_ne hab.symm, upd_ne hyb.symm, hR]
  cases pb <;> cases t <;> simp

theorem threeSub_ay {m : ℕ} {a b y : Fin m} (hab : a ≠ b) (hya : y ≠ a) (hyb : y ≠ b)
    {R : BF m} (hIa : IndepOf a R) (hIb : IndepOf b R) (pa pb : Bool) (hy : ¬IndepOf y R) :
    ThreeSub (prl a b pa pb R) a y := by
  obtain ⟨z0, hz0⟩ := exists_flip hy
  have key := prl_ay_val hab hya hyb hIa hIb pa pb
  by_cases hr : R (upd y false z0) = false
  · have hr1 : R (upd y true z0) = true := by
      cases h : R (upd y true z0)
      · exact absurd (hr.trans h.symm) hz0
      · rfl
    refine ⟨(pa, false), (pa, true), (!pa, false), ⟨upd b (xor pb false) z0, ?_⟩,
      ⟨upd b (xor pb true) z0, ?_⟩, ⟨upd b (xor pb false) z0, ?_⟩⟩
    · dsimp only; simp only [key, hr, hr1]; cases pa <;> simp
    · dsimp only; simp only [key, hr, hr1]; cases pa <;> simp
    · dsimp only; simp only [key, hr, hr1]; cases pa <;> simp
  · have hr0 : R (upd y false z0) = true := by simpa using hr
    have hr1 : R (upd y true z0) = false := by
      cases h : R (upd y true z0)
      · rfl
      · exact absurd (hr0.trans h.symm) hz0
    refine ⟨(pa, false), (pa, true), (!pa, true), ⟨upd b (xor pb false) z0, ?_⟩,
      ⟨upd b (xor pb false) z0, ?_⟩, ⟨upd b (xor pb true) z0, ?_⟩⟩
    · dsimp only; simp only [key, hr0, hr1]; cases pa <;> simp
    · dsimp only; simp only [key, hr0, hr1]; cases pa <;> simp
    · dsimp only; simp only [key, hr0, hr1]; cases pa <;> simp

theorem threeSub_by {m : ℕ} {a b y : Fin m} (hab : a ≠ b) (hya : y ≠ a) (hyb : y ≠ b)
    {R : BF m} (hIa : IndepOf a R) (hIb : IndepOf b R) (pa pb : Bool) (hy : ¬IndepOf y R) :
    ThreeSub (prl a b pa pb R) b y := by
  rw [prl_swap]
  exact threeSub_ay hab.symm hyb hya hIb hIa _ _ hy

theorem threeSub_lift {m : ℕ} {a b x y : Fin m} (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) {R : BF m} (hIa : IndepOf a R) (hIb : IndepOf b R)
    (pa pb : Bool) (h : ThreeSub R x y) : ThreeSub (prl a b pa pb R) x y := by
  have hS : ∀ p q, Sub R x y p q → Sub (prl a b pa pb R) x y p q := by
    rintro p q ⟨z, hz⟩
    refine ⟨upd a pa (upd b pb z), ?_⟩
    have ev : ∀ r : Bool × Bool, prl a b pa pb R
        (upd x r.1 (upd y r.2 (upd a pa (upd b pb z)))) = R (upd x r.1 (upd y r.2 z)) := by
      intro r
      have : R (upd x r.1 (upd y r.2 (upd a pa (upd b pb z)))) = R (upd x r.1 (upd y r.2 z)) := by
        refine indep2_congr hIa hIb _ _ ?_
        intro w hwa hwb
        by_cases hwx : w = x
        · subst hwx; simp
        by_cases hwy : w = y
        · subst hwy; simp [upd_ne hwx]
        · simp [upd_ne hwx, upd_ne hwy, upd_ne hwa, upd_ne hwb]
      simp only [prl, upd_ne hxa.symm, upd_ne hya.symm, upd_ne hxb.symm, upd_ne hyb.symm,
        upd_same, upd_ne hab.symm, Bool.xor_self, if_true, this]
    rw [ev, ev]; exact hz
  obtain ⟨p1, p2, p3, h12, h13, h23⟩ := h
  exact ⟨p1, p2, p3, hS _ _ h12, hS _ _ h13, hS _ _ h23⟩

theorem Ch.threeSub {ω : ℕ} (hω : 1 ≤ ω) {m : ℕ} {f : BF m} {n s : ℕ} (h : Ch ω f n s)
    (hs : s = 0) (hn : 1 ≤ n) :
    ∀ x y : Fin m, x ≠ y → ¬IndepOf x f → ¬IndepOf y f → ThreeSub f x y := by
  induction h with
  | triv _ => omega
  | single _ _ _ _ => omega
  | @pair a b pa pb R n s hab hC hIa hIb h' ih =>
    intro x y hxy hx hy
    have depR : ∀ w, w ≠ a → w ≠ b → ¬IndepOf w (prl a b pa pb R) → ¬IndepOf w R :=
      fun w hwa hwb hw hI => hw (prl_indep_other hwa hwb hI pa pb)
    by_cases hxa : x = a
    · subst hxa
      by_cases hyb : y = b
      · subst hyb; exact threeSub_ab hab hC hIa hIb pa pb
      · have hya : y ≠ x := hxy.symm
        exact threeSub_ay hab hya hyb hIa hIb pa pb (depR y hya hyb hy)
    by_cases hxb : x = b
    · subst hxb
      by_cases hya : y = a
      · subst hya
        exact threeSub_symm hxy.symm (threeSub_ab hab hC hIa hIb pa pb)
      · have hyb : y ≠ x := hxy.symm
        exact threeSub_by hab hya hyb hIa hIb pa pb (depR y hya hyb hy)
    by_cases hya : y = a
    · subst hya
      by_cases hxb' : x = b
      · exact absurd hxb' hxb
      · exact threeSub_symm hxy.symm (threeSub_ay hab hxa hxb hIa hIb pa pb (depR x hxa hxb hx))
    by_cases hyb : y = b
    · subst hyb
      exact threeSub_symm hxy.symm (threeSub_by hab hxa hxb hIa hIb pa pb (depR x hxa hxb hx))
    have hxR := depR x hxa hxb hx
    have hyR := depR y hya hyb hy
    have hnR : 1 ≤ n := by
      by_contra hn0
      have hT := h'.zero_triv hω (by omega)
      obtain ⟨z, c, hzc⟩ : ∃ z c, R (upd x c z) ≠ R z := by
        unfold IndepOf at hxR; push Not at hxR; exact hxR
      obtain ⟨z', c', hzc'⟩ : ∃ z c, R (upd y c z) ≠ R z := by
        unfold IndepOf at hyR; push Not at hyR; exact hyR
      exact triv_dep_unique hT hxy hzc hzc'
    exact threeSub_lift hab hxa hxb hya hyb hIa hIb pa pb (ih hs hnR x y hxy hxR hyR)

/-! ### The lower bound for chains with pair weight `3` -/

theorem gate_dep_x {m : ℕ} {x y : Fin m} (hxy : x ≠ y) (G : Bool → Bool → Bool)
    (hT : ¬Triv (fun z : Fin m → Bool => G (z x) (z y))) :
    ¬IndepOf x (fun z : Fin m → Bool => G (z x) (z y)) := by
  intro hI
  apply hT
  have e : (fun z : Fin m → Bool => G (z x) (z y)) = fun z => G false (z y) := by
    funext z
    have := hI z false
    simpa [upd_same, upd_ne hxy.symm] using this.symm
  rw [e]
  exact triv_comp (G false) (triv_proj y)

theorem gate_dep_y {m : ℕ} {x y : Fin m} (hxy : x ≠ y) (G : Bool → Bool → Bool)
    (hT : ¬Triv (fun z : Fin m → Bool => G (z x) (z y))) :
    ¬IndepOf y (fun z : Fin m → Bool => G (z x) (z y)) := by
  intro hI
  apply hT
  have e : (fun z : Fin m → Bool => G (z x) (z y)) = fun z => G (z x) false := by
    funext z
    have := hI z false
    simpa [upd_same, upd_ne hxy] using this.symm
  rw [e]
  exact triv_comp (fun a => G a false) (triv_proj x)

/-- **Gate elimination for chains.**  Every straight-line family containing a chain function of
total weight `n` (pair levels weigh `3`) has at least `n` non-trivial classes. -/
theorem ch_lower {m : ℕ} : ∀ (k : ℕ) (S : Finset (BF m)), N S ≤ k → SL S →
    ∀ (f : BF m) (n s : ℕ), Ch 3 f n s → IsWire S f → n ≤ N S := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro S hk hS f n s h hW
  by_cases hn : n = 0
  · omega
  have hfT : ¬Triv f := h.not_triv (by norm_num) (by omega)
  have hf : f ∈ S := hW.resolve_left fun ha => hfT (atom_triv ha)
  have step : ∀ (t : Fin m) (c : Bool) (j n' s' : ℕ), 1 ≤ j →
      N (S.image (precomp (upd t c))) + j ≤ N S → Ch 3 (fixv t c f) n' s' → n ≤ n' + j →
      n ≤ N S := by
    intro t c j n' s' hj hkill h' hnj
    have := ih (N (S.image (precomp (upd t c)))) (by omega) _ le_rfl
      (sl_cmp _ (upd_atom t c) hS) _ _ _ h' (isWire_cmp _ (upd_atom t c) hW)
    omega
  by_cases hs : 1 ≤ s
  · obtain ⟨x, c, n', s', hdep, h1, hn', hnc⟩ := h.remove_single (by norm_num) hs
    exact step x c 1 n' s' le_rfl (kill_one hS x c ⟨f, hf, hfT, hdep⟩) h1 (by omega)
  have hs0 : s = 0 := by omega
  obtain ⟨x, y, hxy, G, hg, hgT, hd⟩ := dichotomy hS hf hfT
  rcases hd with ⟨t, _, hk2⟩ | hfac
  · obtain ⟨c, n', s', h1, h2, _⟩ := h.restrict (by norm_num : 2 ≤ 3) t
    exact step t c 2 n' s' (by norm_num) (hk2 c) h1 (by omega)
  · by_cases hIx : IndepOf x f
    · have hkill := kill_one hS x false ⟨_, hg, hgT, gate_dep_x hxy G hgT⟩
      have e : fixv x false f = f := indep_self_fixv false hIx
      exact step x false 1 n s le_rfl hkill (by rw [e]; exact h) (by omega)
    · by_cases hIy : IndepOf y f
      · have hkill := kill_one hS y false ⟨_, hg, hgT, gate_dep_y hxy G hgT⟩
        have e : fixv y false f = f := indep_self_fixv false hIy
        exact step y false 1 n s le_rfl hkill (by rw [e]; exact h) (by omega)
      · exact absurd (hfac f hf hfT)
          (not_fac_of_threeSub hxy G (h.threeSub (by norm_num) hs0 (by omega) x y hxy hIx hIy))

/-! ### `LE` is a chain -/

/-- `[a ≤ b]` for the numbers read (most significant bit first) at the positions `ka`, `kb`. -/
def LEG {m w : ℕ} (ka kb : Fin w → Fin m) : BF m :=
  fun z => decide (val (fun j => z (ka j)) ≤ val (fun j => z (kb j)))

theorem LEG_succ {m w : ℕ} (ka kb : Fin (w + 1) → Fin m) :
    LEG ka kb = prl (ka 0) (kb 0) false false
      (LEG (fun j : Fin w => ka j.succ) (fun j : Fin w => kb j.succ)) := by
  funext z
  simp only [LEG, prl, Bool.false_xor]
  rw [val_cons (fun j => z (ka j)), val_cons (fun j => z (kb j))]
  have hA := val_lt (fun j : Fin w => z (ka j.succ))
  have hB := val_lt (fun j : Fin w => z (kb j.succ))
  generalize val (fun j : Fin w => z (ka j.succ)) = A at *
  generalize val (fun j : Fin w => z (kb j.succ)) = B at *
  cases z (ka 0) <;> cases z (kb 0) <;> simp <;> omega

theorem LEG_indep {m w : ℕ} {ka kb : Fin w → Fin m} {t : Fin m} (ha : ∀ j, ka j ≠ t)
    (hb : ∀ j, kb j ≠ t) : IndepOf t (LEG ka kb) := by
  intro z c
  simp only [LEG, upd_ne (ha _), upd_ne (hb _)]

theorem LEG_one {ω m : ℕ} (ka kb : Fin 1 → Fin m) (hne : ka 0 ≠ kb 0) :
    Ch ω (LEG ka kb) 1 1 := by
  have e : LEG ka kb = sgl (ka 0) true false (litv (kb 0) false) := by
    funext z
    have hl : Fin.last 0 = (0 : Fin 1) := rfl
    simp only [LEG, sgl, litv, val, hl]
    cases z (ka 0) <;> cases z (kb 0) <;> simp
  rw [e]
  refine Ch.single ?_ ?_ (Ch.triv (Or.inr ⟨kb 0, false, rfl⟩))
  · rintro ⟨k, hk⟩
    have h1 := congrFun hk (fun _ => false)
    have h2 := congrFun hk (fun _ => true)
    simp only [litv] at h1 h2
    simp_all
  · intro z c; simp [litv, upd_ne hne.symm]

theorem ch_LEG {ω : ℕ} (hω : 1 ≤ ω) {m : ℕ} : ∀ (w : ℕ) (ka kb : Fin (w + 1) → Fin m),
    Function.Injective ka → Function.Injective kb → (∀ i j, ka i ≠ kb j) →
    Ch ω (LEG ka kb) (ω * w + 1) 1
  | 0, ka, kb, _, _, hd => by simpa using LEG_one ka kb (hd 0 0)
  | w + 1, ka, kb, hka, hkb, hd => by
    have ih := ch_LEG hω w (fun j : Fin (w + 1) => ka j.succ) (fun j : Fin (w + 1) => kb j.succ)
      (fun i j h => Fin.succ_injective _ (hka h)) (fun i j h => Fin.succ_injective _ (hkb h))
      (fun i j => hd _ _)
    have hC : ¬Cst (LEG (fun j : Fin (w + 1) => ka j.succ) (fun j : Fin (w + 1) => kb j.succ)) :=
      fun hc => ih.not_triv hω (by omega) (Or.inl hc)
    rw [LEG_succ]
    have := Ch.pair (pa := false) (pb := false) (hd 0 0) hC
      (LEG_indep (fun j => fun e => Fin.succ_ne_zero j (hka e)) (fun j => (hd 0 j.succ).symm))
      (LEG_indep (fun j => hd j.succ 0) (fun j => fun e => Fin.succ_ne_zero j (hkb e))) ih
    have e : ω * w + 1 + ω = ω * (w + 1) + 1 := by ring
    rwa [e] at this

theorem ch_LE (w : ℕ) : Ch 3 (LE (w + 1)) (3 * w + 1) 1 :=
  ch_LEG (ω := 3) (by norm_num) (m := 2 * (w + 1)) w
    (fun j : Fin (w + 1) => (pos (0 : Fin 2) j : Fin (2 * (w + 1))))
    (fun j : Fin (w + 1) => (pos (1 : Fin 2) j : Fin (2 * (w + 1))))
    (fun j j' h => (pos_injective h).2) (fun j j' h => (pos_injective h).2)
    (fun i j h => absurd (pos_injective h).1 (by decide))

/-- **One comparison in `B₂` needs `3w - 2` gates.** -/
theorem cmp_size_ge_three {w : ℕ} (hw : 1 ≤ w) (C : Circuit (fullSignature 2 Bool) (2 * w) 1)
    (hC : ComputesLE w C) : 3 * w - 2 ≤ C.size := by
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  have hSL := sl_gateSet C.program B2 (fanInAtMost_two_full C.program)
  have hW : IsWire (gateSet C.program B2) (LE (w' + 1)) := by
    have e : (LE (w' + 1)) = C.program.wireFunction B2 (C.outputs 0) := by
      funext z; exact (hC z).symm
    rw [e]; exact isWire_wireFunction _ _ _
  have h1 := ch_lower _ _ le_rfl hSL _ _ _ (ch_LE w') hW
  have hc : (gateSet C.program B2).card ≤ C.size := by
    simpa [gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin C.size)))
      (f := fun j => C.program.gateFunction B2 j))
  have := (N_le_card (gateSet C.program B2)).trans hc
  omega

/-- The proved instance of `CmpLowerOpen`: `c w = 3w - 2`. -/
theorem cmpLowerOpen_three : CmpLowerOpen (fun w => 3 * w - 2) := by
  intro w C hC
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp
  · exact cmp_size_ge_three hw C hC

/-! ### 5(ii): the single extra fact that lifts `3w - 2` to `4w - 3` -/

/-- **REFUTED as stated (2026-12-20); kept for the record, see `PairKillMinOpen` for the repaired
step.**  The universal statement over all straight-line families is false: a family can be padded
(each input `x_i` is hidden behind masks, `Y_i = x_i + z_i + r_i`, every summand of
`F = maj(x1,x2,maj(x3,x4,x5))` is computed as a product of shares masked by a fresh pad) so that
`F` is a wire (`Ch 4 F 8 0`) but every eligible two-variable fixing (only fixings of two inputs
with three essential variables left qualify) loses exactly two classes (`X_i = x_i + z_i`), never
four.  Checked exactly by `data/core/cmp_b2/pairkill_check.py` (729 classes before, 727 after
each of the 16 eligible fixings; independent of `data/astra/pair_counter.py`).  There is no Lean
proof of `¬ PairKillOpen` (the smallest witness has 186 variables).  The statement fails because it
asks the *given* family to lose four classes; padding is defeated by asking for a family of
minimum size, i.e. `PairKillMinOpen`.

**Original docstring.**  **OPEN (the lifting fact, 5(ii)).**  In a straight-line family `S` containing a pure pair
chain `f` (the carry-in comparator `LT_k ∨ (EQ_k ∧ e)`, up to renaming and literals; `Ch 4 f n 0`
with `n = 4 k ≥ 4`), there is one pair level `(a, b)` and constants `(α, β)` that tie the pair
such that fixing both variables removes the level (the result is again a pure pair chain of
weight `n - 4`) and kills **four** classes.

One variable alone cannot be asked for three kills: in the "pivot chain" every single constant
restriction kills at most two gates (`data/core/STATUS_cmp.md`), while fixing both variables of
one stage kills all four of its gates.  `ch_lower_four` below shows this fact implies the
lower bound `4w - 3` for one `B₂` comparison; `ch_lower` (proved, `3`-weight pair levels, two
kills per variable) is the same argument with `4` replaced by `3`. -/
def PairKillOpen : Prop :=
  ∀ (m : ℕ) (S : Finset (BF m)), SL S → ∀ (f : BF m) (n : ℕ), Ch 4 f n 0 → 1 ≤ n →
    IsWire S f → ∃ (a b : Fin m) (α β : Bool) (n' : ℕ), a ≠ b ∧
      Ch 4 (fixv b β (fixv a α f)) n' 0 ∧ n' + 4 = n ∧
      N ((S.image (precomp (upd a α))).image (precomp (upd b β))) + 4 ≤ N S

/-- `PairKillOpen` gives the weight-`4` chain bound. -/
theorem ch_lower_four (H : PairKillOpen) {m : ℕ} : ∀ (k : ℕ) (S : Finset (BF m)), N S ≤ k →
    SL S → ∀ (f : BF m) (n s : ℕ), Ch 4 f n s → IsWire S f → n ≤ N S := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro S hk hS f n s h hW
  by_cases hn : n = 0
  · omega
  have hfT : ¬Triv f := h.not_triv (by norm_num) (by omega)
  have hf : f ∈ S := hW.resolve_left fun ha => hfT (atom_triv ha)
  by_cases hs : 1 ≤ s
  · obtain ⟨x, c, n', s', hdep, h1, hn', hnc⟩ := h.remove_single (by norm_num) hs
    have hkill := kill_one hS x c ⟨f, hf, hfT, hdep⟩
    have := ih (N (S.image (precomp (upd x c)))) (by omega) _ le_rfl
      (sl_cmp _ (upd_atom x c) hS) _ _ _ h1 (isWire_cmp _ (upd_atom x c) hW)
    omega
  · have hs0 : s = 0 := by omega
    subst hs0
    obtain ⟨a, b, α, β, n', _, h1, hn', hkill⟩ := H m S hS f n h (by omega) hW
    have := ih _ (by omega) _ le_rfl
      (sl_cmp _ (upd_atom b β) (sl_cmp _ (upd_atom a α) hS)) _ _ _ h1
      (isWire_cmp _ (upd_atom b β) (isWire_cmp _ (upd_atom a α) hW))
    omega

theorem ch_LE_four (w : ℕ) : Ch 4 (LE (w + 1)) (4 * w + 1) 1 :=
  ch_LEG (ω := 4) (by norm_num) (m := 2 * (w + 1)) w
    (fun j : Fin (w + 1) => (pos (0 : Fin 2) j : Fin (2 * (w + 1))))
    (fun j : Fin (w + 1) => (pos (1 : Fin 2) j : Fin (2 * (w + 1))))
    (fun j j' h => (pos_injective h).2) (fun j j' h => (pos_injective h).2)
    (fun i j h => absurd (pos_injective h).1 (by decide))

/-- Conditional `4w - 3`: from `PairKillOpen`. -/
theorem cmpLowerOpen_four_of_pairKill (H : PairKillOpen) :
    CmpLowerOpen (fun w => 4 * w - 3) := by
  intro w C hC
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  have hSL := sl_gateSet C.program B2 (fanInAtMost_two_full C.program)
  have hW : IsWire (gateSet C.program B2) (LE (w' + 1)) := by
    have e : (LE (w' + 1)) = C.program.wireFunction B2 (C.outputs 0) := by
      funext z; exact (hC z).symm
    rw [e]; exact isWire_wireFunction _ _ _
  have h1 := ch_lower_four H _ _ le_rfl hSL _ _ _ (ch_LE_four w') hW
  have hc : (gateSet C.program B2).card ≤ C.size := by
    simpa [gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin C.size)))
      (f := fun j => C.program.gateFunction B2 j))
  have := (N_le_card (gateSet C.program B2)).trans hc
  show 4 * (w' + 1) - 3 ≤ C.size
  omega

/-- `PairKillOpen` gives `TwoKeyCheckerTarget` (`4w - 3`) for every `w`. -/
theorem twoKeyCheckerTarget_of_pairKill (H : PairKillOpen) : ∀ w, TwoKeyCheckerTarget w :=
  cmpLowerOpen_four_iff.1 (cmpLowerOpen_four_of_pairKill H)

/-! ### The repaired step: minimum families (padding cannot defeat it) -/

/-- **OPEN (repaired lifting fact).**  If a straight-line family `S` has a pure pair chain
`f` (`Ch 4 f n 0`, `n ≥ 1`) as a wire, then for some pair `(a, b)` and tie constants `(α, β)` the
restriction `f' = fixv b β (fixv a α f)` is a pure pair chain of weight `n - 4` and **some**
straight-line family `S'` having `f'` as a wire has `N S' + 4 ≤ N S`.  `S'` is not required to be
the restriction of `S`, so padding `S` only makes the hypothesis easier.  Equivalently
`Nmin f ≥ Nmin f' + 4` where `Nmin` is the least `N` of a family with the given wire; this
holds for the ripple chain and (checked by `pairkill_check.py`) for every minimum family of the
3-variable pure pair chains and for all 65 optimal `LE_2` circuits (tie on the MSB pair leaves
`LE_1`, `N : 5 → 1`). -/
def PairKillMinOpen : Prop :=
  ∀ (m : ℕ) (S : Finset (BF m)), SL S → ∀ (f : BF m) (n : ℕ), Ch 4 f n 0 → 1 ≤ n →
    IsWire S f → ∃ (a b : Fin m) (α β : Bool) (n' : ℕ) (S' : Finset (BF m)), a ≠ b ∧
      Ch 4 (fixv b β (fixv a α f)) n' 0 ∧ n' + 4 = n ∧
      SL S' ∧ IsWire S' (fixv b β (fixv a α f)) ∧ N S' + 4 ≤ N S

/-- **OPEN (image form, for minimum families only).**  As `PairKillOpen`, but only for families
`S` of minimum `N` among the families with wire `f`.  Stronger than `PairKillMinOpen`
(`pairKillMin_of_image`), weaker than `PairKillOpen`. -/
def PairKillMinImageOpen : Prop :=
  ∀ (m : ℕ) (S : Finset (BF m)), SL S → ∀ (f : BF m) (n : ℕ), Ch 4 f n 0 → 1 ≤ n →
    IsWire S f → (∀ S' : Finset (BF m), SL S' → IsWire S' f → N S ≤ N S') →
    ∃ (a b : Fin m) (α β : Bool) (n' : ℕ), a ≠ b ∧
      Ch 4 (fixv b β (fixv a α f)) n' 0 ∧ n' + 4 = n ∧
      N ((S.image (precomp (upd a α))).image (precomp (upd b β))) + 4 ≤ N S

theorem pairKillMinImage_of_pairKill (H : PairKillOpen) : PairKillMinImageOpen :=
  fun m S hS f n h hn hW _ => H m S hS f n h hn hW

/-- A family of least `N` with wire `f` below any given one. -/
theorem exists_min_family {m : ℕ} (f : BF m) (S : Finset (BF m)) (hS : SL S) (hW : IsWire S f) :
    ∃ S0 : Finset (BF m), SL S0 ∧ IsWire S0 f ∧ N S0 ≤ N S ∧
      ∀ S' : Finset (BF m), SL S' → IsWire S' f → N S0 ≤ N S' := by
  classical
  have hex : ∃ k, ∃ S' : Finset (BF m), SL S' ∧ IsWire S' f ∧ N S' = k := ⟨_, S, hS, hW, rfl⟩
  obtain ⟨S0, h0, h0W, hk⟩ := Nat.find_spec hex
  refine ⟨S0, h0, h0W, ?_, ?_⟩
  · rw [hk]; exact Nat.find_min' hex ⟨S, hS, hW, rfl⟩
  · intro S' h' hW'
    rw [hk]; exact Nat.find_min' hex ⟨S', h', hW', rfl⟩

theorem pairKillMin_of_image (H : PairKillMinImageOpen) : PairKillMinOpen := by
  intro m S hS f n h hn hW
  obtain ⟨S0, h0, h0W, hle, hmin⟩ := exists_min_family f S hS hW
  obtain ⟨a, b, α, β, n', hab, h1, hn', hkill⟩ := H m S0 h0 f n h hn h0W hmin
  exact ⟨a, b, α, β, n', _, hab, h1, hn', sl_cmp _ (upd_atom b β) (sl_cmp _ (upd_atom a α) h0),
    isWire_cmp _ (upd_atom b β) (isWire_cmp _ (upd_atom a α) h0W), by omega⟩

theorem pairKillMin_of_pairKill (H : PairKillOpen) : PairKillMinOpen :=
  pairKillMin_of_image (pairKillMinImage_of_pairKill H)

/-- `PairKillMinOpen` gives the weight-`4` chain bound. -/
theorem ch_lower_four_min (H : PairKillMinOpen) {m : ℕ} : ∀ (k : ℕ) (S : Finset (BF m)),
    N S ≤ k → SL S → ∀ (f : BF m) (n s : ℕ), Ch 4 f n s → IsWire S f → n ≤ N S := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro S hk hS f n s h hW
  by_cases hn : n = 0
  · omega
  have hfT : ¬Triv f := h.not_triv (by norm_num) (by omega)
  have hf : f ∈ S := hW.resolve_left fun ha => hfT (atom_triv ha)
  by_cases hs : 1 ≤ s
  · obtain ⟨x, c, n', s', hdep, h1, hn', hnc⟩ := h.remove_single (by norm_num) hs
    have hkill := kill_one hS x c ⟨f, hf, hfT, hdep⟩
    have := ih (N (S.image (precomp (upd x c)))) (by omega) _ le_rfl
      (sl_cmp _ (upd_atom x c) hS) _ _ _ h1 (isWire_cmp _ (upd_atom x c) hW)
    omega
  · have hs0 : s = 0 := by omega
    subst hs0
    obtain ⟨a, b, α, β, n', S', _, h1, hn', hS', hW', hkill⟩ := H m S hS f n h (by omega) hW
    have := ih (N S') (by omega) S' le_rfl hS' _ _ _ h1 hW'
    omega

/-- Conditional `4w - 3` from the repaired step. -/
theorem cmpLowerOpen_four_of_pairKillMin (H : PairKillMinOpen) :
    CmpLowerOpen (fun w => 4 * w - 3) := by
  intro w C hC
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  have hSL := sl_gateSet C.program B2 (fanInAtMost_two_full C.program)
  have hW : IsWire (gateSet C.program B2) (LE (w' + 1)) := by
    have e : (LE (w' + 1)) = C.program.wireFunction B2 (C.outputs 0) := by
      funext z; exact (hC z).symm
    rw [e]; exact isWire_wireFunction _ _ _
  have h1 := ch_lower_four_min H _ _ le_rfl hSL _ _ _ (ch_LE_four w') hW
  have hc : (gateSet C.program B2).card ≤ C.size := by
    simpa [gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin C.size)))
      (f := fun j => C.program.gateFunction B2 j))
  have := (N_le_card (gateSet C.program B2)).trans hc
  show 4 * (w' + 1) - 3 ≤ C.size
  omega

/-- `PairKillMinOpen` gives `TwoKeyCheckerTarget` (`4w - 3`) for every `w`. -/
theorem twoKeyCheckerTarget_of_pairKillMin (H : PairKillMinOpen) : ∀ w, TwoKeyCheckerTarget w :=
  cmpLowerOpen_four_iff.1 (cmpLowerOpen_four_of_pairKillMin H)

#print axioms cmp_size_ge_three
#print axioms cmpLowerOpen_three
#print axioms twoKeyCheckerTarget_of_pairKill
#print axioms pairKillMin_of_pairKill
#print axioms twoKeyCheckerTarget_of_pairKillMin

end SortVsCheck
