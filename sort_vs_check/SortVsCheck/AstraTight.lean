module

public import SortVsCheck.AstraMuxStep
public import SortVsCheck.Relative

/-! # Rigidity of an exact one-class loss at the last top bit -/

@[expose] public section

namespace SortVsCheck
open scoped Classical

/-- In a masked family with exact loss one, the masking reader is a valid singleton
kill set. Every nontrivial class outside that set survives, and restriction is
injective on those surviving classes. -/
theorem Mask.Masked.tight_singleton {m : ℕ} {t : Fin m} {c : Bool} {T : Finset (BF m)}
    (hm : Mask.Masked t c T)
    (htight : N (T.image (precomp (upd t c))) + 1 = N T) :
    ∃ g ∈ T, ¬Triv g ∧ ¬IndepOf t g ∧
      (∀ f ∈ T, ¬Triv f → Mask.Thru t g f) ∧
      (Triv (precomp (upd t c) g) ∨ ∃ h ∈ T, ¬Triv h ∧ IndepOf t h ∧
        norm (precomp (upd t c) h) = norm (precomp (upd t c) g)) ∧
      ∀ u ∈ T, ¬Triv u → norm u ≠ norm g →
        ¬Triv (precomp (upd t c) u) ∧
        ∀ v ∈ T, ¬Triv v → norm v ≠ norm g →
          norm (precomp (upd t c) v) = norm (precomp (upd t c) u) → norm v = norm u := by
  obtain ⟨g, hg, op, h, hw, hI, hge, hgT, hgI, hthru, _⟩ := hm
  have hk := Mask.kill_g c hw hI hge
  refine ⟨g, hg, hgT, hgI, hthru, hk, fun u hu huT hne => ?_⟩
  have hK : ∀ k ∈ ({norm g} : Finset (BF m)), ∃ f ∈ T, ¬Triv f ∧ norm f = k := by
    intro k hk'
    exact ⟨g, hg, hgT, (Finset.mem_singleton.mp hk').symm⟩
  have hdead : ∀ f ∈ T, norm f ∈ ({norm g} : Finset (BF m)) →
      Triv (precomp (upd t c) f) ∨
      ∃ v ∈ T, ¬Triv v ∧ norm v ∉ ({norm g} : Finset (BF m)) ∧
        norm (precomp (upd t c) v) = norm (precomp (upd t c) f) := by
    intro f _ hf
    have he := cmp_congr (upd t c) (Finset.mem_singleton.mp hf)
    rcases hk with ht | ⟨v, hv, hvT, hvI, hve⟩
    · exact Or.inl ((triv_congr he).2 ht)
    · exact Or.inr ⟨v, hv, hvT,
        fun hvK => hgI (Mask.indepOf_congr (Finset.mem_singleton.mp hvK) hvI),
        hve.trans he.symm⟩
  have h := drop_set_tight (upd t c) (upd_atom t c) {norm g} hK hdead
    (by simpa using htight) hu huT (by simpa using hne)
  simpa only [Finset.mem_singleton] using h

/-- If the double-zero residual attains `B+1`, the last zero fixing attains
`B`, including after dropping the fixed coordinates, and the family before that fixing is masked. -/
theorem muxResidual_tight {w B : ℕ} (hB : SortFamBound 3 (w + 1) B)
    {S : Finset (BF (3 * (w + 2)))} {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort (n := 3) (w := w + 2) F) (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hN : N (twoTopZeroW S i j) = B + 1) :
    let T := twoTopZeroW S i j
    let U := T.image (precomp (upd (pos k 0) false))
    N U = B ∧ N U + 1 = N T ∧ N (U.image (precomp (emb0n 3 (w + 1)))) = B ∧
      Mask.Masked (pos k 0) false T := by
  let T := twoTopZeroW S i j
  let U := T.image (precomp (upd (pos k 0) false))
  change N U = B ∧ N U + 1 = N T ∧ N (U.image (precomp (emb0n 3 (w + 1)))) = B ∧
      Mask.Masked (pos k 0) false T
  change N T = B + 1 at hN
  have hR := univ_erase_pair i j k hjk hij hik
  obtain ⟨_, _, _, _, hex⟩ := two_data hF hS hW hjk hR
  have hT : SL T := sl_cmp _ (upd_atom (pos j 0) false) (sl_cmp _ (upd_atom (pos i 0) false) hS)
  have hU : U = S.image (precomp (zero (∅ : Finset (Fin 3)))) := by
    have hz : (({j, k} : Finset (Fin 3)).erase j).erase k = ∅ := by
      ext a
      simp
      tauto
    rw [← hz, ← image_zero_upd, ← image_zero_upd, zero_pair_eq S hR]
    rfl
  let e := emb0n 3 (w + 1)
  have hEq : U.image (precomp e) = S.image (precomp e) := by
    rw [hU, Finset.image_image]
    congr 1
    funext f z
    change f (zero ∅ (emb0n 3 (w + 1) z)) = f (emb0n 3 (w + 1) z)
    rw [zero_emb0n]
  have hV : ∀ p, IsWire (S.image (precomp e)) (fun z => lowSort F z p) := by
    intro p
    obtain ⟨r, s, rfl⟩ := pos_surjective p
    rw [lowSort_pos]
    exact isWire_cmp e (emb0n_atom 3 (w + 1)) (hW _)
  have lower := hB _ _ hF.lowSort (sl_cmp e (emb0n_atom 3 (w + 1)) hS) hV
  rw [← hEq] at lower
  have hcmp := N_cmp_le e (emb0n_atom 3 (w + 1)) U
  have hBU := lower.trans hcmp
  change B ≤ N (U.image (precomp (emb0n 3 (w + 1)))) at lower
  change N (U.image (precomp (emb0n 3 (w + 1)))) ≤ N U at hcmp
  rcases Mask.masking_dichotomy hT (pos k 0) false hex with h2 | hm
  · change N U + 2 ≤ N T at h2
    omega
  · have h1 := hm.drop_one
    change N U + 1 ≤ N T at h1
    exact ⟨by omega, by omega, by omega, hm⟩

/-- Maximum-rank low output after fixing the top bits of the other keys to zero. -/
def maxLowResidual {w : ℕ}
    (F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool)
    (k : Fin 3) (l : Fin (w + 1)) : BF (3 * (w + 2)) :=
  precomp (zero {k}) (fun z => F z (pos 2 l.succ))

private theorem maxLow_zero_spike {w : ℕ}
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort (n := 3) (w := w + 2) F) (k a : Fin 3) (l s : Fin (w + 1)) :
    precomp (upd (pos k 0) false) (maxLowResidual F k l)
      (fun p => decide (p = pos a s.succ)) = decide (l = s) := by
  let z : Fin (3 * (w + 2)) → Bool := fun p => decide (p = pos a s.succ)
  have ht (b : Fin 3) : z (pos b 0) = false := by simp [z, pos_eq_iff, (Fin.succ_ne_zero s).symm]
  have hz : zero ({k} : Finset (Fin 3)) z = z := by
    funext p
    obtain ⟨b, r, rfl⟩ := pos_surjective p
    by_cases hr : r = 0
    · subst r
      simp [ht]
    · simp [hr]
  change F (zero {k} (upd (pos k 0) false z)) (pos 2 l.succ) = _
  rw [upd_eq_self (ht k), hz]
  have ha : 0 < val (key z a) := val_pos (j := s.succ) (by simp [key, z])
  have hm (b : Fin 3) (hb : b ≠ a) : val (key z b) < val (key z a) := by
    have hv : val (key z b) = 0 := val_eq_zero (fun r => by simp [key, z, pos_eq_iff, hb])
    omega
  have he := congrFun (hF.last_of_max hm 2 (by decide)) l.succ
  simpa [key, z, pos_eq_iff] using he

private theorem maxLow_zero_zero {w : ℕ}
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort (n := 3) (w := w + 2) F) (k : Fin 3) (l : Fin (w + 1)) :
    precomp (upd (pos k 0) false) (maxLowResidual F k l) (fun _ => false) = false := by
  let z : Fin (3 * (w + 2)) → Bool := fun _ => false
  have hz : zero ({k} : Finset (Fin 3)) z = z := by
    funext p
    obtain ⟨b, r, rfl⟩ := pos_surjective p
    simp [z]
  change F (zero {k} (upd (pos k 0) false z)) (pos 2 l.succ) = _
  rw [upd_eq_self (show z (pos k 0) = false from rfl), hz]
  obtain ⟨π, hπ⟩ := (hF z).1
  exact congrFun (hπ 2) l.succ

/-- Each maximum-rank low output is nontrivial under last-top zero, and its
class is distinct from every other maximum-rank low output class on that slice. -/
theorem maxLowResidual_zero_classes {w : ℕ}
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort (n := 3) (w := w + 2) F) (k : Fin 3) :
    let f := fun l => precomp (upd (pos k 0) false) (maxLowResidual F k l)
    (∀ l, ¬Triv (f l)) ∧ Function.Injective (fun l => norm (f l)) := by
  let f := fun l => precomp (upd (pos k 0) false) (maxLowResidual F k l)
  change (∀ l, ¬Triv (f l)) ∧ Function.Injective (fun l => norm (f l))
  have hzero (l : Fin (w + 1)) : f l (fun _ => false) = false := maxLow_zero_zero hF k l
  have hone (l : Fin (w + 1)) (a : Fin 3) :
      f l (fun p => decide (p = pos a l.succ)) = true := by
    simpa [f] using maxLow_zero_spike hF k a l l
  constructor
  · intro l h
    rcases h with ⟨b, hb⟩ | ⟨p, b, hb⟩
    · exact Bool.false_ne_true ((hzero l).symm.trans
        ((congrFun hb _).trans ((congrFun hb _).symm.trans (hone l 0))))
    · have hz := congrFun hb (fun _ => false)
      rw [hzero] at hz
      have hb0 : b = false := by simpa using hz.symm
      subst b
      have h0 := congrFun hb (fun q => decide (q = pos (0 : Fin 3) l.succ))
      have h1 := congrFun hb (fun q => decide (q = pos (1 : Fin 3) l.succ))
      rw [hone l 0] at h0
      rw [hone l 1] at h1
      have e0 : p = pos (0 : Fin 3) l.succ := by simpa using h0.symm
      have e1 : p = pos (1 : Fin 3) l.succ := by simpa using h1.symm
      exact (by decide : (0 : Fin 3) ≠ 1) (pos_injective (e0.symm.trans e1)).1
  · intro l s hl
    rcases norm_eq_cases hl with he | he
    · have h := congrFun he (fun p => decide (p = pos (0 : Fin 3) l.succ))
      rw [hone l 0] at h
      change true = precomp (upd (pos k 0) false) (maxLowResidual F k s) _ at h
      rw [maxLow_zero_spike hF k 0 s l] at h
      exact (by simpa using h.symm : s = l).symm
    · have h := congrFun he (fun _ => false)
      change f l (fun _ => false) = !(f s (fun _ => false)) at h
      rw [hzero, hzero] at h
      contradiction

/-- On the last-top-one slice, the remaining key is the unique maximum. -/
theorem maxLowResidual_one_literal {w : ℕ}
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort (n := 3) (w := w + 2) F) (k : Fin 3) (l : Fin (w + 1)) :
    precomp (upd (pos k 0) true) (maxLowResidual F k l) = fun z => z (pos k l.succ) := by
  funext z
  let x := zero ({k} : Finset (Fin 3)) (upd (pos k 0) true z)
  have ht : x (pos k 0) = true := by simp [x]
  have hf (a : Fin 3) (ha : a ≠ k) : x (pos a 0) = false := by simp [x, ha]
  have h := congrFun (hF.max_unique ht hf 2 (by decide)) l.succ
  change F x (pos 2 l.succ) = _
  rw [show F x (pos 2 l.succ) = x (pos k l.succ) from h]
  simp [x, upd_ne, pos_eq_iff]

/-- The last-top-one restriction kills the `w+1` distinct maximum-rank low classes.
No assumption on the class count of the zero slice is needed. -/
theorem twoTopZeroW_lastTopOne_loss {w : ℕ}
    {S : Finset (BF (3 * (w + 2)))} {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort (n := 3) (w := w + 2) F)
    (hW : ∀ p, IsWire S (fun z => F z p))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    N ((twoTopZeroW S i j).image (precomp (upd (pos k 0) true))) + (w + 1) ≤
      N (twoTopZeroW S i j) := by
  let T := twoTopZeroW S i j
  let g := maxLowResidual F k
  have hT : T = S.image (precomp (zero ({k} : Finset (Fin 3)))) := by
    have hR := univ_erase_pair i j k hjk hij hik
    have hz : ({j, k} : Finset (Fin 3)).erase j = {k} := by ext a; simp [hjk]
    rw [← hz, ← image_zero_upd, zero_pair_eq S hR]
    rfl
  have hzero := maxLowResidual_zero_classes hF k
  have hgT (l : Fin (w + 1)) : ¬Triv (g l) :=
    fun h => hzero.1 l (triv_cmp _ (upd_atom (pos k 0) false) h)
  have hg (l : Fin (w + 1)) : g l ∈ T := by
    rw [hT]
    exact (isWire_cmp _ (zero_atom {k}) (hW (pos 2 l.succ))).resolve_left
      (fun h => hgT l (atom_triv h))
  have hinj : Function.Injective (fun l => norm (g l)) :=
    fun _ _ h => hzero.2 (cmp_congr (upd (pos k 0) false) h)
  let K := Finset.univ.image (fun l => norm (g l))
  have hc : K.card = w + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have h := drop_set (upd (pos k 0) true) (upd_atom (pos k 0) true) (S := T) K (by
    intro n hn
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hn
    exact ⟨g l, hg l, hgT l, rfl⟩) (by
    intro f _ hf
    obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hf
    refine Or.inl ((triv_congr (cmp_congr _ hl)).1 ?_)
    rw [show precomp (upd (pos k 0) true) (g l) = _ from maxLowResidual_one_literal hF k l]
    exact atom_triv (.inr ⟨pos k l.succ, rfl⟩))
  rwa [hc] at h


/-- A mask that flips on every row cannot feed a maximum low output
directly through a binary gate with a last-top-independent partner. -/
theorem maxLowResidual_no_toggle_gate {w : ℕ}
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort (n := 3) (w := w + 2) F) (k : Fin 3) (l : Fin (w+1))
    {g v : BF (3 * (w+2))}
    (flip : ∀ z, g (upd (pos k 0) false z) ≠ g (upd (pos k 0) true z))
    (hv : IndepOf (pos k 0) v) (op : Bool → Bool → Bool) :
    maxLowResidual F k l ≠ fun z => op (g z) (v z) := by
  intro gate
  let t := pos k (0 : Fin (w+2))
  let spike := fun a : Fin 3 => fun p => decide (p = pos a l.succ)
  let z : Fin (3 * (w+2)) → Bool := fun _ => false
  have one (x) : op (g (upd t true x)) (v x) = x (pos k l.succ) := by
    have e := congrFun (maxLowResidual_one_literal hF k l) x
    simp only [gate,precomp,hv _ _] at e
    exact e
  have hit (a : Fin 3) : op (g (upd t false (spike a))) (v (spike a)) = true := by
    have e := maxLow_zero_spike hF k a l l
    simp only [gate,precomp,hv _ _,decide_true] at e
    exact e
  have miss : op (g (upd t false z)) (v z) = false := by
    have e := maxLow_zero_zero hF k l
    simp only [gate,precomp,hv _ _] at e
    exact e
  have column (x) (b : Bool) (h0 : op (g (upd t false x)) (v x) = b)
      (h1 : x (pos k l.succ) = b) (d : Bool) : op d (v x) = b := by
    have h := (one x).trans h1
    have ne : g (upd t false x) ≠ g (upd t true x) := flip x
    have cases' : d = g (upd t false x) ∨ d = g (upd t true x) := by
      revert ne
      generalize g (upd t false x) = a
      generalize g (upd t true x) = c
      cases a <;> cases c <;> cases d <;> decide
    rcases cases' with rfl | rfl <;> assumption
  have c0 := column z false miss rfl
  have c1 := column (spike k) true (hit k) (by simp [spike])
  obtain ⟨a,ha⟩ := exists_ne k
  have low := hit a
  have high : op (g (upd t true (spike a))) (v (spike a)) = false := by
    rw [one]
    simp [spike,pos_eq_iff,Ne.symm ha]
  have neq : v z ≠ v (spike k) := by
    intro he
    have e := c0 false
    rw [he,c1] at e
    contradiction
  have cases' : v (spike a) = v z ∨ v (spike a) = v (spike k) := by
    revert neq
    generalize v z = b
    generalize v (spike k) = c
    generalize v (spike a) = d
    cases b <;> cases c <;> cases d <;> decide
  rcases cases' with e | e
  · rw [e,c0] at low
    contradiction
  · rw [e,c1] at high
    contradiction
/-- A literal input at first occurrence gives parity, except possibly
when the winner's own low bit being true forces the output true. -/
theorem maxLowResidual_literal_cases {w : ℕ}
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort (n := 3) (w := w + 2) F) (k : Fin 3) (l : Fin (w+1))
    (p : Fin (3 * (w+2))) (v : BF (3 * (w+2))) (op : Bool → Bool → Bool)
    (fresh : norm v ≠ norm (maxLowResidual F k l))
    (gate : ∀ z, maxLowResidual F k l z = op (z p) (v z)) :
    (∃ c : Bool, ∀ x y, op x y = xor c (xor x y)) ∨
    (p = pos k l.succ ∧ ∀ y, op true y = true) := by
  let t := pos k (0 : Fin (w+2))
  let q := pos k l.succ
  let f := maxLowResidual F k l
  have both (d : Bool) (hd : d = false ∨ p ≠ q) (b : Bool) : ∃ y, op d y = b := by
    by_cases ht : d = false ∧ p = t
    · obtain ⟨rfl,rfl⟩ := ht
      cases b
      · have h := maxLow_zero_zero hF k l
        simp [precomp,gate,upd] at h
        exact ⟨_,h⟩
      · have h := maxLow_zero_spike hF k k l l
        simp only [precomp,decide_true] at h
        rw [gate] at h
        simp [t,upd] at h
        exact ⟨_,h⟩
    by_cases hp : p = q
    · have e := hd.resolve_right (not_not.mpr hp)
      subst d
      subst p
      obtain ⟨a,ha⟩ := exists_ne k
      cases b
      · have h := maxLow_zero_zero hF k l
        simp only [precomp,gate] at h
        simpa [q,upd,pos_eq_iff] using (show ∃ y, op (upd t false (fun _ => false) q) y = false from ⟨_,h⟩)
      · have h := maxLow_zero_spike hF k a l l
        simp only [precomp,gate,decide_true] at h
        change op (upd t false (fun i => decide (i = pos a l.succ)) q) _ = true at h
        simp [t,q,upd,pos_eq_iff,Ne.symm ha] at h
        exact ⟨_,h⟩
    let z := fun i => if i = q then b else d
    have h := congrFun (maxLowResidual_one_literal hF k l) z
    simp only [precomp,gate] at h
    have e : upd t true z p = d := by
      by_cases he : p = t
      · cases d <;> simp_all [upd]
      simp [upd,he,z,hp]
    rw [show upd (pos k 0) true z p = d from e] at h
    exact ⟨_,h.trans (by simp [z,q])⟩
  have col (d : Bool) (hd : d = false ∨ p ≠ q) : op d false ≠ op d true := by
    obtain ⟨a,ha⟩ := both d hd false
    obtain ⟨b,hb⟩ := both d hd true
    cases a <;> cases b <;> grind
  have c := col false (.inl rfl)
  by_cases eq : op true false = op true true
  · have hp : p = q := by_contra fun h => col true (.inr h) eq
    refine Or.inr ⟨hp,?_⟩
    have h := congrFun (maxLowResidual_one_literal hF k l) (fun _ => true)
    simp [precomp,gate,upd] at h
    intro y
    generalize v _ = u at h
    cases y <;> cases u <;> grind
  left
  have ne : op false false ≠ op true false := by
    intro same
    have e (x y) : op x y = xor (op false false) y := by
      cases x <;> cases y <;> cases h : op false false <;> grind
    have he : f = fun z => xor (op false false) (v z) := funext fun z => (gate z).trans (e _ _)
    apply fresh
    change norm v = norm f
    rw [he]
    cases op false false <;> simp [norm_not]
  refine ⟨op false false,?_⟩
  intro x y
  cases x <;> cases y <;> cases h : op false false <;> grind

/-- A higher bit in another key defeats the own-bit forcing exception. -/
theorem maxLowResidual_literal_parity {w : ℕ}
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort (n := 3) (w := w + 2) F) (k : Fin 3) (l : Fin (w+1)) (hl : l ≠ 0)
    (p : Fin (3 * (w+2))) (v : BF (3 * (w+2))) (op : Bool → Bool → Bool)
    (fresh : norm v ≠ norm (maxLowResidual F k l))
    (gate : ∀ z, maxLowResidual F k l z = op (z p) (v z)) :
    ∃ c : Bool, ∀ x y, op x y = xor c (xor x y) := by
  rcases maxLowResidual_literal_cases hF k l p v op fresh gate with h | ⟨rfl,force⟩
  · exact h
  obtain ⟨a,ha⟩ := exists_ne k
  let x := fun i => decide (i = pos a (Fin.succ (0 : Fin (w+1))) ∨ i = pos k l.succ)
  have ht (b : Fin 3) : x (pos b 0) = false := by simp [x,pos_eq_iff,(Fin.succ_ne_zero l).symm]
  have hz : zero ({k} : Finset (Fin 3)) x = x := by
    funext i
    obtain ⟨b,r,rfl⟩ := pos_surjective i
    by_cases hr : r = 0
    · subst r
      simp [ht]
    simp [hr]
  have hm (b : Fin 3) (hb : b ≠ a) : val (key x b) < val (key x a) := by
    rw [val_cons (key x b), val_cons (key x a)]
    rw [val_cons (fun j : Fin (w+1) => key x b j.succ),
        val_cons (fun j : Fin (w+1) => key x a j.succ)]
    have hlt := val_lt (fun j : Fin w => key x b j.succ.succ)
    have e0 : key x b 0 = key x a 0 := (ht b).trans (ht a).symm
    have e1 : key x a (Fin.succ 0) = true := by simp [key,x]
    have e2 : key x b (Fin.succ 0) = false := by simp [key,x,pos_eq_iff,hb,show (1 : Fin (w+2)) ≠ l.succ from fun h => hl (Fin.succ_injective _ h.symm)]
    rw [e0,e1,e2]
    simp only [Bool.toNat_true,Bool.toNat_false]
    omega
  have he := congrFun (hF.last_of_max hm 2 (by decide)) l.succ
  have wrong := gate x
  change F (zero {k} x) (pos 2 l.succ) = _ at wrong
  rw [hz,show x (pos k l.succ) = true by simp [x],force] at wrong
  change F x (pos 2 l.succ) = x (pos a l.succ) at he
  rw [wrong] at he
  have ne : l.succ ≠ (1 : Fin (w+2)) := fun h => hl (Fin.succ_injective _ h)
  simp [x,pos_eq_iff,ne,ha] at he

private theorem parity_spike {w : ℕ}
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort (n := 3) (w := w + 2) F) (k : Fin 3) (i : Fin (w+1))
    (p : Fin (3 * (w+2))) (u : BF (3 * (w+2))) (c : Bool)
    (gu : ∀ z, maxLowResidual F k i z = xor c (xor (z p) (u z)))
    (q : Fin (3 * (w+2))) :
    let z : Fin (3 * (w+2)) → Bool := fun _ => false
    ∃ x, x q = z q ∧ u x ≠ u z ∧
      ∀ j, j ≠ i → maxLowResidual F k j x = maxLowResidual F k j z := by
    intro z
    obtain ⟨b,r,rfl⟩ := pos_surjective p
    obtain ⟨e,s,rfl⟩ := pos_surjective q
    obtain ⟨a,ab,ae⟩ : ∃ a : Fin 3, b ≠ a ∧ e ≠ a := by clear gu; revert b e; decide
    let x := fun h => decide (h = pos a i.succ)
    have ht : x (pos k 0) = false := by simp [x,pos_eq_iff,(Fin.succ_ne_zero i).symm]
    have hit (l) : maxLowResidual F k l x = decide (l = i) := by
      have h := maxLow_zero_spike hF k a l i
      change maxLowResidual F k l (upd (pos k 0) false x) = _ at h
      rwa [upd_eq_self ht] at h
    have miss (l) : maxLowResidual F k l z = false := by
      have h := maxLow_zero_zero hF k l
      change maxLowResidual F k l (upd (pos k 0) false z) = _ at h
      rwa [upd_eq_self (show z (pos k 0) = false by rfl)] at h
    refine ⟨x,by simp [x,z,pos_eq_iff,ae],?_,fun j hj => by simp [hit,miss,hj]⟩
    intro eq
    have h := hit i
    rw [gu,eq,show x (pos b r) = z (pos b r) by simp [x,z,pos_eq_iff,ab],← gu,miss] at h
    simp at h

/-- Two literal parity gates for different outputs cannot share a parent
class, even if their literal coordinates differ. -/
theorem maxLowResidual_parity_distinct {w : ℕ}
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort (n := 3) (w := w + 2) F) (k : Fin 3)
    {i j : Fin (w+1)} (hne : i ≠ j)
    (p q : Fin (3 * (w+2))) (u v : BF (3 * (w+2))) (c d : Bool)
    (gu : ∀ z, maxLowResidual F k i z = xor c (xor (z p) (u z)))
    (gv : ∀ z, maxLowResidual F k j z = xor d (xor (z q) (v z))) :
    norm u ≠ norm v := by
  obtain ⟨x,eq,ne,same⟩ := parity_spike hF k i p u c gu q
  have h := same j (Ne.symm hne)
  rw [gv,gv,eq] at h
  have ev : v x = v (fun _ => false) := by simpa using h
  intro he
  rcases norm_eq_cases he with rfl | rfl <;> exact ne (by simp [ev])

/-- The other parity parent changes on spikes away from any one
additional coordinate. This excludes literals and other maximum bits. -/
theorem maxLowResidual_parity_parent {w : ℕ}
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort (n := 3) (w := w + 2) F) (k : Fin 3) (i : Fin (w+1))
    (p : Fin (3 * (w+2))) (u : BF (3 * (w+2))) (c : Bool)
    (gu : ∀ z, maxLowResidual F k i z = xor c (xor (z p) (u z))) :
    ¬Triv u ∧ ∀ j, norm u ≠ norm (maxLowResidual F k j) := by
  let z : Fin (3 * (w+2)) → Bool := fun _ => false
  have test := parity_spike hF k i p u c gu
  constructor
  · rintro (⟨b,rfl⟩ | ⟨q,b,rfl⟩)
    · obtain ⟨_,_,ne,_⟩ := test p
      exact ne rfl
    obtain ⟨x,eq,ne,_⟩ := test q
    exact ne (congrArg (xor b) eq)
  intro j eq
  by_cases h : j = i
  · subst j
    have a := gu z
    have b := gu (fun _ => true)
    change _ = xor c (xor false (u z)) at a
    rcases norm_eq_cases eq with rfl | rfl <;> cases c <;> simp at a b
  obtain ⟨x,_,ne,same⟩ := test p
  rcases norm_eq_cases eq with rfl | rfl <;> exact ne (by simp [same j h])

/-- Chain parents are distinct nontrivial classes outside the maximum
outputs, and collapse for every substitution fixing those outputs. -/
theorem maxLowResidual_chain_classes {w : ℕ}
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort (n := 3) (w := w + 2) F) (k : Fin 3)
    (D : Finset (Fin (w+1))) (rank : Fin (w+1) → ℕ)
    (u : Fin (w+1) → BF (3 * (w+2))) (c : Fin (w+1) → Bool)
    (v : Fin (w+1) → BF (3 * (w+2)))
    (link : ∀ i ∈ D, (∃ p, v i = fun z => z p) ∨
      ∃ j ∈ D, rank j < rank i ∧ v i = u j)
    (g : ∀ i ∈ D, ∀ z, u i z = xor (xor (c i) (maxLowResidual F k i z)) (v i z))
    (e : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool)
    (he : ∀ q, Atom (fun z => e z q))
    (fix : ∀ i, ∃ b, ∀ z, maxLowResidual F k i (e z) = b) :
    (∀ i ∈ D, ¬Triv (u i) ∧ ∀ j, norm (u i) ≠ norm (maxLowResidual F k j)) ∧
    (D.image (fun i => norm (u i))).card = D.card ∧
    ∀ i ∈ D, Triv (precomp e (u i)) := by
  let f := maxLowResidual F k
  let B := D.image (fun i => norm (u i))
  let z : Fin (3 * (w+2)) → Bool := fun _ => false
  let x := fun (a : Fin 3) (i : Fin (w+1)) (p : Fin (3 * (w+2))) => decide (p = pos a i.succ)
  have hit (a i l) : f l (x a i) = decide (l = i) := by
    have ht : x a i (pos k 0) = false := by simp [x,pos_eq_iff,(Fin.succ_ne_zero i).symm]
    have h := maxLow_zero_spike hF k a l i
    change f l (upd (pos k 0) false (x a i)) = _ at h
    rwa [upd_eq_self ht] at h
  have miss (l) : f l z = false := by
    have h := maxLow_zero_zero hF k l
    change f l (upd (pos k 0) false z) = _ at h
    rwa [upd_eq_self (show z (pos k 0) = false by rfl)] at h
  have state (i) (hi : i ∈ D) : Triv (precomp e (u i)) ∧
      ∃ b : Fin 3, ∀ a, b ≠ a → ∀ l, rank i ≤ rank l →
        u i (x a l) = xor (decide (i = l)) (u i z) := by
    induction i using (measure rank).wf.induction with
    | h i ih =>
      have prev : Triv (precomp e (v i)) ∧
          ∃ b : Fin 3, ∀ a, b ≠ a → ∀ l, rank i ≤ rank l → v i (x a l) = v i z := by
        rcases link i hi with ⟨p,hp⟩ | ⟨j,hj,lt,eq⟩
        · obtain ⟨b,r,rfl⟩ := pos_surjective p
          rw [hp]
          exact ⟨atom_triv (he _),b,fun a ha l _ => by simp [x,z,pos_eq_iff,ha]⟩
        obtain ⟨nt,b,hb⟩ := ih j lt hj
        rw [eq]
        refine ⟨nt,b,?_⟩
        intro a ha l le
        have ne : j ≠ l := fun h => (lt_of_lt_of_le lt le).ne (congrArg rank h)
        simp [hb a ha l (lt.le.trans le),ne]
      obtain ⟨nt,b,hb⟩ := prev
      refine ⟨?_,b,?_⟩
      · obtain ⟨d,hd⟩ := fix i
        have eq : precomp e (u i) = fun y => xor (xor (c i) d) (precomp e (v i) y) := by
          funext y
          simp only [precomp,g i hi,hd]
        rw [eq]
        cases xor (c i) d <;> simp
        · exact nt
        exact (triv_congr (norm_not _)).mpr nt
      intro a ha l le
      rw [g i hi,g i hi,hb a ha l le,show maxLowResidual F k i (x a l) = _ from hit a l i,
        show maxLowResidual F k i z = _ from miss i]
      cases c i <;> cases decide (i = l) <;> cases v i z <;> rfl
  have par (i) (hi : i ∈ D) : ¬Triv (u i) ∧ ∀ j, norm (u i) ≠ norm (f j) := by
    obtain ⟨b,hb⟩ := (state i hi).2
    have flip (a) (ha : b ≠ a) : u i (x a i) ≠ u i z := by simp [hb a ha i le_rfl]
    obtain ⟨a,ha⟩ := exists_ne b
    constructor
    · rintro (⟨d,h⟩ | ⟨p,d,h⟩)
      · exact flip a ha.symm (by rw [h])
      obtain ⟨t,r,rfl⟩ := pos_surjective p
      obtain ⟨m,bm,tm⟩ := (by decide : ∀ b t : Fin 3, ∃ m, b ≠ m ∧ t ≠ m) b t
      exact flip m bm (by simp [h,x,z,pos_eq_iff,tm])
    intro j eq
    by_cases ne : j ≠ i
    · apply flip a ha.symm
      rcases norm_eq_cases eq with h | h <;> simp [h,hit,miss,ne]
    have ji := not_not.mp ne
    subst j
    have constant : ∀ y, v i y = v i z := by
      intro y
      have h := g i hi y
      have hz := g i hi z
      change u i y = xor (xor (c i) (f i y)) (v i y) at h
      change u i z = xor (xor (c i) (f i z)) (v i z) at hz
      have cancel : ∀ a b d r : Bool, xor a b = xor (xor d b) r → r = xor a d := by decide
      rcases norm_eq_cases eq with heq | heq <;> rw [heq] at h hz
      · exact (cancel false (f i y) (c i) (v i y) (by simpa using h) : v i y = xor false (c i)).trans
          (cancel false (f i z) (c i) (v i z) (by simpa using hz)).symm
      exact (cancel true (f i y) (c i) (v i y) (by simpa using h)).trans
        (cancel true (f i z) (c i) (v i z) (by simpa using hz)).symm
    rcases link i hi with ⟨p,hp⟩ | ⟨j,hj,_,hjv⟩
    · have h := constant (fun _ => true)
      simp [hp,z] at h
    obtain ⟨t,ht⟩ := (state j hj).2
    obtain ⟨m,hm⟩ := exists_ne t
    have h := constant (x m j)
    simp [hjv,ht m hm.symm j le_rfl] at h
  have sep (i) (hi : i ∈ D) (j) (hj : j ∈ D) (le : rank j ≤ rank i)
      (ne : j ≠ i) (eq : norm (u i) = norm (u j)) : False := by
    obtain ⟨b,hb⟩ := (state i hi).2
    obtain ⟨t,ht⟩ := (state j hj).2
    obtain ⟨a,ab,at'⟩ := (by decide : ∀ b t : Fin 3, ∃ m, b ≠ m ∧ t ≠ m) b t
    have h := hb a ab i le_rfl
    rcases norm_eq_cases eq with heq | heq <;> simp [heq,ht a at' i le,ne] at h
  have cb : B.card = D.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj eq
    by_contra ne
    rcases le_total (rank j) (rank i) with le | le
    · exact sep i hi j hj le (Ne.symm ne) eq
    exact sep j hj i hi le ne eq.symm
  exact ⟨par,cb,fun i hi => (state i hi).1⟩

/-- Parity outputs may reuse earlier parity parents, including branching
chains rooted at input projections. -/
theorem maxLowResidual_chain_loss {w : ℕ}
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort (n := 3) (w := w + 2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (hW : ∀ i, IsWire T (maxLowResidual F k i))
    (D : Finset (Fin (w+1))) (rank : Fin (w+1) → ℕ)
    (u : Fin (w+1) → BF (3 * (w+2))) (c : Fin (w+1) → Bool)
    (hu : ∀ i ∈ D, IsWire T (u i))
    (v : Fin (w+1) → BF (3 * (w+2)))
    (link : ∀ i ∈ D, (∃ p, v i = fun z => z p) ∨
      ∃ j ∈ D, rank j < rank i ∧ v i = u j)
    (g : ∀ i ∈ D, ∀ z, u i z = xor (xor (c i) (maxLowResidual F k i z)) (v i z))
    (e : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool)
    (he : ∀ q, Atom (fun z => e z q))
    (fix : ∀ i, ∃ b, ∀ z, maxLowResidual F k i (e z) = b) :
    N (T.image (precomp e)) + (w+1) + D.card ≤ N T := by
  let f := maxLowResidual F k
  let A := Finset.univ.image (fun i => norm (f i))
  let B := D.image (fun i => norm (u i))
  obtain ⟨par,cb,dead⟩ := maxLowResidual_chain_classes hF k D rank u c v link g e he fix
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hx
    exact (par i hi).2 j eq.symm
  have ca : A.card = w+1 := by
    have inj : Function.Injective (fun i => norm (f i)) :=
      fun _ _ h => (maxLowResidual_zero_classes hF k).2 (cmp_congr (upd (pos k 0) false) h)
    simp [A,Finset.card_image_of_injective _ inj]
  have card : (A ∪ B).card = (w+1) + D.card := by rw [Finset.card_union_of_disjoint dis,ca,cb]
  rw [Nat.add_assoc,← card]
  apply drop_set e he
  · intro x hx
    rcases Finset.mem_union.mp hx with a | b
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp a
      have nt : ¬Triv (f i) := fun t =>
        (maxLowResidual_zero_classes hF k).1 i (triv_cmp _ (upd_atom (pos k 0) false) t)
      exact ⟨_,(hW i).resolve_left (fun t => nt (atom_triv t)),nt,rfl⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp b
    have nt := (par i hi).1
    exact ⟨_,(hu i hi).resolve_left (fun t => nt (atom_triv t)),nt,rfl⟩
  intro v _ hv
  left
  rcases Finset.mem_union.mp hv with a | b
  · obtain ⟨i,_,eq⟩ := Finset.mem_image.mp a
    obtain ⟨d,hd⟩ := fix i
    exact (triv_congr (cmp_congr e eq)).mp (.inl ⟨d,funext hd⟩)
  obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp b
  apply (triv_congr (cmp_congr e eq)).mp
  exact dead i hi

/-- Any atom substitution making all maximum low bits constant also
loses one additional class per selected literal parity output. -/
theorem maxLowResidual_parity_loss {w : ℕ}
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort (n := 3) (w := w + 2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (hW : ∀ i, IsWire T (maxLowResidual F k i))
    (D : Finset (Fin (w+1))) (p : Fin (w+1) → Fin (3 * (w+2)))
    (u : Fin (w+1) → BF (3 * (w+2))) (c : Fin (w+1) → Bool)
    (hu : ∀ i ∈ D, IsWire T (u i))
    (g : ∀ i ∈ D, ∀ z, maxLowResidual F k i z = xor (c i) (xor (z (p i)) (u i z)))
    (e : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool)
    (he : ∀ q, Atom (fun z => e z q))
    (fix : ∀ i, ∃ b, ∀ z, maxLowResidual F k i (e z) = b) :
    N (T.image (precomp e)) + (w+1) + D.card ≤ N T := by
  apply maxLowResidual_chain_loss hF k hW D (fun _ => 0) u c hu
    (fun i z => z (p i)) (fun i _ => Or.inl ⟨p i,rfl⟩) _ e he fix
  intro i hi z
  rw [g i hi]
  cases c i <;> cases z (p i) <;> cases u i z <;> rfl

/-- Keep a competing key strictly positive at s, and toggle its bit i.
A transmitting reader must flip on both rows. The chain parent flips on
exactly one, since every earlier link has the same response on both. -/
theorem maxLowResidual_chain_mask_pair {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    (P : Finset (Fin (w+1))) (depth : Fin (w+1) → ℕ)
    (u : Fin (w+1) → BF (3 * (w+2))) (c : Fin (w+1) → Bool)
    (v : Fin (w+1) → BF (3 * (w+2)))
    (link : ∀ i ∈ P, (∃ p, v i = fun z => z p) ∨
      ∃ j ∈ P, depth j < depth i ∧ v i = u j)
    (g : ∀ i ∈ P, ∀ z, u i z = xor (xor (c i) (maxLowResidual F k i z)) (v i z))
    (i) (hi : i ∈ P) (s) (ns : i ≠ s) :
    ¬IndepOf (pos k 0) (u i) ∧
      ∀ r, (∀ l, Mask.Thru (pos k 0) r (maxLowResidual F k l)) → norm (u i) ≠ norm r := by
  obtain ⟨a,ha⟩ := exists_ne k
  let t := pos k (0 : Fin (w+2))
  let x := fun (l : Bool) (p : Fin (3 * (w+2))) =>
    decide (p = pos a s.succ) || (l && decide (p = pos a i.succ))
  let delta := fun (b : BF (3 * (w+2))) l =>
    xor (b (upd t false (x l))) (b (upd t true (x l)))
  have changeBit (j l) : delta (maxLowResidual F k j) l =
      (decide (j = s) || (l && decide (j = i))) := by
    have ht (b : Fin 3) : x l (pos b 0) = false := by
      simp [x,pos_eq_iff,(Fin.succ_ne_zero s).symm,(Fin.succ_ne_zero i).symm]
    have hz : zero ({k} : Finset (Fin 3)) (x l) = x l := by
      funext p
      obtain ⟨b,r,rfl⟩ := pos_surjective p
      by_cases hr : r = 0
      · subst r
        simp [ht]
      simp [hr]
    have hm (b : Fin 3) (hb : b ≠ a) : val (key (x l) b) < val (key (x l) a) := by
      rw [val_eq_zero (b := key (x l) b) (fun r => by simp [key,x,pos_eq_iff,hb])]
      exact val_pos (j := s.succ) (by simp [key,x])
    have e0 : maxLowResidual F k j (upd t false (x l)) = x l (pos a j.succ) := by
      change F (zero {k} (upd (pos k 0) false (x l))) (pos 2 j.succ) = _
      rw [upd_eq_self (ht k),hz]
      exact congrFun (hF.last_of_max hm 2 (by decide)) j.succ
    have e1 := congrFun (maxLowResidual_one_literal hF k j) (x l)
    change maxLowResidual F k j (upd t true (x l)) = _ at e1
    simp [delta,e0,e1,x,pos_eq_iff,Ne.symm ha]
  have step (j) (hj : j ∈ P) (l) :
      delta (u j) l = xor (decide (j = s) || (l && decide (j = i))) (delta (v j) l) := by
    rw [← changeBit]
    simp only [delta,g j hj]
    generalize c j = b
    generalize maxLowResidual F k j (upd t false (x l)) = p
    generalize maxLowResidual F k j (upd t true (x l)) = q
    generalize v j (upd t false (x l)) = m
    generalize v j (upd t true (x l)) = n
    cases b <;> cases p <;> cases q <;> cases m <;> cases n <;> rfl
  have same (j) (hj : j ∈ P) (le : depth j ≤ depth i) :
      delta (v j) false = delta (v j) true := by
    induction j using (measure depth).wf.induction with
    | h j ih =>
      rcases link j hj with ⟨p,hp⟩ | ⟨l,hl,lt,eq⟩
      · by_cases h : p = t <;> simp [hp,delta,upd,h]
      have ni : l ≠ i := fun h => (lt_of_lt_of_le lt le).ne (congrArg depth h)
      rw [eq,step l hl,step l hl,ih l lt hl (lt.le.trans le)]
      simp [ni]
  have diff : delta (u i) false ≠ delta (u i) true := by
    rw [step i hi,step i hi,same i hi le_rfl]
    simp [ns]
  constructor
  · intro ind
    apply diff
    simp [delta,show ∀ z b, u i (upd t b z) = u i z from ind]
  intro r thru eq
  have flip (l) : delta r l = true := by
    obtain ⟨K,hK⟩ := thru s
    have h := changeBit s l
    simp [delta,hK] at h
    by_contra! bad
    have e : r (upd t false (x l)) = r (upd t true (x l)) := by simpa [delta] using bad
    rw [e] at h
    simp [t,upd] at h
  have resp (l) : delta (u i) l = delta r l := by
    rcases norm_eq_cases eq with h | h
    · rw [h]
    simp [delta,h]
  exact diff ((resp false).trans ((flip false).trans ((flip true).symm.trans (resp true).symm)))

theorem maxLowResidual_chain_mask_separation {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    (P : Finset (Fin (w+1))) (depth : Fin (w+1) → ℕ)
    (u : Fin (w+1) → BF (3 * (w+2))) (c : Fin (w+1) → Bool)
    (v : Fin (w+1) → BF (3 * (w+2)))
    (link : ∀ i ∈ P, (∃ p, v i = fun z => z p) ∨
      ∃ j ∈ P, depth j < depth i ∧ v i = u j)
    (g : ∀ i ∈ P, ∀ z, u i z = xor (xor (c i) (maxLowResidual F k i z)) (v i z))
    (s) (hs : s ∉ P) (i) (hi : i ∈ P) :
    ¬IndepOf (pos k 0) (u i) ∧
      ∀ r, (∀ l, Mask.Thru (pos k 0) r (maxLowResidual F k l)) → norm (u i) ≠ norm r := by
  exact maxLowResidual_chain_mask_pair hF k P depth u c v link g i hi s (fun e => hs (e ▸ hi))

/-- The filter may remove a chain parent for every maximum low index. -/
theorem maxLowResidual_filter_masked_full {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    (P : Finset (Fin (w+1))) (depth : Fin (w+1) → ℕ)
    (u : Fin (w+1) → BF (3 * (w+2))) (c : Fin (w+1) → Bool)
    (v : Fin (w+1) → BF (3 * (w+2)))
    (link : ∀ i ∈ P, (∃ p, v i = fun z => z p) ∨
      ∃ j ∈ P, depth j < depth i ∧ v i = u j)
    (g : ∀ i ∈ P, ∀ z, u i z = xor (xor (c i) (maxLowResidual F k i z)) (v i z))
    (hw : 2 ≤ w+1) {T : Finset (BF (3 * (w+2)))} {d : Bool}
    (hW : ∀ i, IsWire T (maxLowResidual F k i))
    (hm : Mask.Masked (pos k 0) d T) :
    Mask.Masked (pos k 0) d (T.filter (fun y => norm y ∉ P.image (fun i => norm (u i)))) := by
  obtain ⟨r,hr,op,b,hb,ib,eq,nt,dep,thru,last⟩ := hm
  have all (i) : Mask.Thru (pos k 0) r (maxLowResidual F k i) := by
    have ne : ¬Triv (maxLowResidual F k i) := fun t =>
      (maxLowResidual_zero_classes hF k).1 i (triv_cmp _ (upd_atom (pos k 0) false) t)
    exact thru _ ((hW i).resolve_left (fun a => ne (atom_triv a))) ne
  have other (i : Fin (w+1)) : ∃ s, i ≠ s := by
    let : Nontrivial (Fin (w+1)) := Fin.nontrivial_iff_two_le.mpr hw
    exact exists_ne i |>.imp fun _ h => Ne.symm h
  have sep (i) (hi : i ∈ P) := maxLowResidual_chain_mask_pair hF k P depth u c v link g i hi
    (other i).choose (other i).choose_spec
  refine ⟨r,Finset.mem_filter.mpr ⟨hr,?_⟩,op,b,hb.imp_right (fun h => Finset.mem_filter.mpr ⟨h,?_⟩),
    ib,eq,nt,dep,fun f hf => thru f (Finset.mem_filter.mp hf).1,
    last.imp_left (fun h f hf => h f (Finset.mem_filter.mp hf).1)⟩
  · intro h
    obtain ⟨i,hi,e⟩ := Finset.mem_image.mp h
    exact (sep i hi).2 r all e
  intro h
  obtain ⟨i,hi,e⟩ := Finset.mem_image.mp h
  exact (sep i hi).1 (Mask.indepOf_congr e.symm ib)

theorem maxLowResidual_filter_masked {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    (P : Finset (Fin (w+1))) (depth : Fin (w+1) → ℕ)
    (u : Fin (w+1) → BF (3 * (w+2))) (c : Fin (w+1) → Bool)
    (v : Fin (w+1) → BF (3 * (w+2)))
    (link : ∀ i ∈ P, (∃ p, v i = fun z => z p) ∨
      ∃ j ∈ P, depth j < depth i ∧ v i = u j)
    (g : ∀ i ∈ P, ∀ z, u i z = xor (xor (c i) (maxLowResidual F k i z)) (v i z))
    (s) (hs : s ∉ P) {T : Finset (BF (3 * (w+2)))} {d : Bool}
    (hW : ∀ i, IsWire T (maxLowResidual F k i))
    (hm : Mask.Masked (pos k 0) d T) :
    Mask.Masked (pos k 0) d (T.filter (fun y => norm y ∉ P.image (fun i => norm (u i)))) := by
  by_cases hw : 2 ≤ w+1
  · exact maxLowResidual_filter_masked_full hF k P depth u c v link g hw hW hm
  have empty : P = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have eq : i = s := by omega
    exact hs (eq ▸ hi)
  simpa [empty] using hm

end SortVsCheck
