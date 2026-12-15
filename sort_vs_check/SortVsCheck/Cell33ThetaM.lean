module

public import SortVsCheck.Cell33ThetaL

/-!
# Cell `(3, w)` THETA, part M: two extra non-new indices (cases A and B)

THETA0, first top output `o` of AND/OR type with inputs `p, q` constant on `Q_c`. If at most one
of `p, q` is a singleton reader, some `c` has two indices outside `X ∪ R` that are non-new under
`Z(0,c)` (`data/cell33/EIGHT.md`, sections 6 and 8, cases (A) and (B)).
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

namespace Theta
open BlockZero

section
variable {m : ℕ} (T : Tc m)

/-- `j` is a usable extra index for `c`. -/
def Good (c : Bool) (j : ℕ) : Prop :=
  j < T.n ∧ NonNew T.g (Zc T.Tt c) j ∧ ¬IsXf T.Tt (T.g j) ∧ ¬IsR T j

/-- Two distinct usable extra indices for some `c`. -/
def TwoExtra : Prop := ∃ c j1 j2, j1 ≠ j2 ∧ Good T c j1 ∧ Good T c j2

/-- `o` is the first top output. -/
def FirstX (o : ℕ) : Prop := o < T.n ∧ IsXf T.Tt (T.g o) ∧ ∀ j < o, ¬IsXf T.Tt (T.g j)

theorem good_of_const {o : ℕ} (ho : FirstX T o) {c : Bool} {j : ℕ} (hj : j < o)
    (hc : ConstOn T.Tt c (T.g j)) (hR : ¬IsR T j) : Good T c j :=
  ⟨lt_trans hj ho.1, nn_const T hc, ho.2.2 j hj, hR⟩

/-- An index before `o`, constant on `Q_c`, yields a usable index `≤` it (equal unless a reader). -/
theorem good_below (hH : HSmall T) {o : ℕ} (ho : FirstX T o) {c : Bool} {p : ℕ} (hp : p < o)
    (hc : ConstOn T.Tt c (T.g p)) : ∃ e ≤ p, Good T c e ∧ (IsR T p → e < p) := by
  by_cases hR : IsR T p
  · obtain ⟨j, hj, hcj, hRj, hXj⟩ := lemmaU T hH c p hR hc
    exact ⟨j, hj.le, ⟨lt_trans (lt_trans hj hp) ho.1, nn_const T hcj, hXj, hRj⟩, fun _ => hj⟩
  · exact ⟨p, le_rfl, good_of_const T ho hp hc hR, fun h => absurd h hR⟩

/-- The data of an AND/OR-type first output. -/
def AndData (o : ℕ) : Prop :=
  ∃ c ju jv x0 y0 k, ju < o ∧ jv < o ∧ ju ≠ jv ∧ ConstOn T.Tt c (T.g ju) ∧
    ConstOn T.Tt c (T.g jv) ∧ ∀ z, T.g o z = xor k (decide (T.g ju z = x0 ∧ T.g jv z = y0))

/-- The joint-flip contradiction: if both inputs of `o` are invariant under flipping `s, t`
together, `o` is not a top output. -/
theorem joint_contra {o : ℕ} (ho : FirstX T o) {s t : Fin m} (hs : s ∈ T.Tt) (ht : t ∈ T.Tt)
    (hst : s ≠ t) (Φ : Bool → Bool → Bool) {P Q : BF m}
    (hgo : ∀ z, T.g o z = Φ (P z) (Q z))
    (hP : ∀ z, P (upd s false (upd t false z)) = P (upd s true (upd t true z)))
    (hQ : ∀ z, Q (upd s false (upd t false z)) = Q (upd s true (upd t true z))) : False := by
  obtain ⟨z, hz⟩ := joint_flip T.hT hs ht hst ho.2.1
  apply hz
  rw [hgo, hgo, hP, hQ]

theorem indep2 {f : BF m} {s t : Fin m} (hs : IndepOf s f) (ht : IndepOf t f) (a : Bool)
    (z : Fin m → Bool) : f (upd s a (upd t a z)) = f z := by
  rw [hs, ht]

/-- The classification step: `G` independent of `s` with `o = k ⊕ [s ⊕ b ⊕ G = x0 ∧ G = y0]`. -/
theorem G_form {o : ℕ} (ho : FirstX T o) {s : Fin m} (hs : s ∈ T.Tt) {G : BF m}
    (hGI : IndepOf s G) {b x0 y0 k : Bool}
    (heq : ∀ z, T.g o z = xor k (decide (xor (z s) (xor b (G z)) = x0 ∧ G z = y0))) :
    ∀ z, G z = xor (xor y0 (!k)) (T.g o (upd s (xor x0 (xor b y0)) z)) := by
  intro z
  rw [heq, upd_same, hGI z]
  cases hG : G z <;> cases y0 <;> cases x0 <;> cases b <;> cases k <;> simp

/-- From `G_form`: `G` has value `xor κ c` on `Q_c`, or is constant. -/
theorem G_cube {o : ℕ} (ho : FirstX T o) {s : Fin m} (hs : s ∈ T.Tt) {G : BF m} {κ' α : Bool}
    (hG : ∀ z, G z = xor κ' (T.g o (upd s α z))) :
    (∃ k0, ∀ z, G z = k0) ∨ ∀ c z, G (Zc T.Tt c z) = xor κ' c := by
  obtain ⟨t, w, hst, hsw, htw, hTt⟩ := triple T.hT hs
  have ht : t ∈ T.Tt := by rw [hTt]; simp
  have hw : w ∈ T.Tt := by rw [hTt]; simp
  obtain ⟨k, hk, hko⟩ := isXf_thr ho.2.1
  have hval : ∀ z, T.g o (upd s α z) =
      decide (k ≤ α.toNat + (z t).toNat + (z w).toNat) := by
    intro z
    rw [hko, hTt, thrOn_three hst hsw htw, upd_same, upd_ne hst.symm, upd_ne hsw.symm]
  rcases hk with rfl | rfl | rfl <;> cases α
  · left; exact ⟨κ', fun z => by rw [hG, hval]; cases z t <;> cases z w <;> simp⟩
  · right; intro c z
    rw [hG, hval]
    have e1 : Zc T.Tt c z t = c := by simp [Zc, ht]
    have e2 : Zc T.Tt c z w = c := by simp [Zc, hw]
    rw [e1, e2]; cases c <;> simp
  · right; intro c z
    rw [hG, hval]
    have e1 : Zc T.Tt c z t = c := by simp [Zc, ht]
    have e2 : Zc T.Tt c z w = c := by simp [Zc, hw]
    rw [e1, e2]; cases c <;> simp
  · right; intro c z
    rw [hG, hval]
    have e1 : Zc T.Tt c z t = c := by simp [Zc, ht]
    have e2 : Zc T.Tt c z w = c := by simp [Zc, hw]
    rw [e1, e2]; cases c <;> simp
  · right; intro c z
    rw [hG, hval]
    have e1 : Zc T.Tt c z t = c := by simp [Zc, ht]
    have e2 : Zc T.Tt c z w = c := by simp [Zc, hw]
    rw [e1, e2]; cases c <;> simp
  · left; exact ⟨!κ', fun z => by rw [hG, hval]; cases z t <;> cases z w <;> simp⟩

/-- From `G_form`: `t ⊕ G` depends on every top `t`. -/
theorem G_B5 {o : ℕ} (ho : FirstX T o) {s : Fin m} (hs : s ∈ T.Tt) {G : BF m} {κ' α : Bool}
    (hGI : IndepOf s G) (hG : ∀ z, G z = xor κ' (T.g o (upd s α z))) :
    ∀ t ∈ T.Tt, ¬IndepOf t (fun z => xor (z t) (G z)) := by
  intro t ht hI
  by_cases hts : t = s
  · subst hts
    have h1 := hI (fun _ => false) true
    have h2 := hGI (fun _ => false) true
    simp only [upd_same] at h1
    rw [h2] at h1
    revert h1
    cases G (fun _ => false) <;> simp
  · obtain ⟨w, hw, hws, hwt⟩ := third_top T hs ht
    obtain ⟨β, hβ⟩ := block_third T.hT hs ht hw (Ne.symm hts) (Ne.symm hws) (Ne.symm hwt)
      ho.2.1 α
    let y : Fin m → Bool := upd w β (upd t false (fun _ => false))
    have hy : upd t true y = upd w β (upd t true (fun _ => false)) := by
      simp only [y]; rw [upd_comm (Ne.symm hwt), show ∀ a b (z : Fin m → Bool),
        upd t a (upd t b z) = upd t a z from fun a b z => by
        funext p; by_cases h : p = t <;> simp [upd, Function.update, h]]
    have h1 := hI y true
    rw [hy] at h1
    beta_reduce at h1
    simp only [y, upd_ne hwt.symm, upd_same] at h1
    rw [hG, hG, ← hβ] at h1
    revert h1
    cases T.g o (upd s α (upd w β (upd t false fun _ => false))) <;> cases κ' <;> simp

/-- **Case (B)**: `p` a singleton reader, `q` not. -/
theorem caseB (hH : HSmall T) (hno : ∀ s ∈ T.Tt, ¬AO T s) {o : ℕ} (ho : FirstX T o)
    {c : Bool} {p q : ℕ} {x0 y0 k : Bool} (hp : p < o) (hq : q < o)
    (hcp : ConstOn T.Tt c (T.g p)) (hcq : ConstOn T.Tt c (T.g q)) (hRp : IsR T p)
    (hRq : ¬IsR T q) (heq : ∀ z, T.g o z = xor k (decide (T.g p z = x0 ∧ T.g q z = y0))) :
    TwoExtra T := by
  obtain ⟨s, hs, hsing⟩ := hRp
  obtain ⟨j, hjp, b, hgp, hcj, hjI⟩ := mask_of T hH c hs hsing hcp
  have hgoodq := good_of_const T ho hq hcq hRq
  have hqn : q < T.n := lt_trans hq ho.1
  by_cases hRj : IsR T j
  · obtain ⟨j', hj'j, hcj', hRj', hXj'⟩ := lemmaU T hH c j hRj hcj
    by_cases hj'q : j' = q
    · exfalso
      subst hj'q
      obtain ⟨s2, hs2, hsing2⟩ := hRj
      have hss : s ≠ s2 := by
        rintro rfl
        have := hsing.2 j (rd_of_firstDep T.toCx hsing2.1)
        omega
      obtain ⟨j2, hj2, b2, hgj, -, hj2I⟩ := mask_of T hH c hs2 hsing2 hcj
      have hj2s : IndepOf s (T.g j2) := indep_before T hsing (by omega)
      have hqs : IndepOf s (T.g j') := indep_before T hsing (by omega)
      have hqs2 : IndepOf s2 (T.g j') := indep_before T hsing2 hj'j
      refine joint_contra T ho hs hs2 hss (fun a b' => xor k (decide (a = x0 ∧ b' = y0))) heq ?_ ?_
      · intro z
        rw [hgp, hgp, hgj, hgj, indep2 hj2s hj2I, indep2 hj2s hj2I]
        simp only [upd_same, upd_ne (Ne.symm hss)]
        cases b <;> cases b2 <;> cases T.g j2 z <;> rfl
      · intro z
        rw [indep2 hqs hqs2, indep2 hqs hqs2]
    · exact ⟨c, j', q, hj'q, ⟨lt_trans (lt_trans hj'j hjp) (lt_trans hp ho.1), nn_const T hcj',
        hXj', hRj'⟩, hgoodq⟩
  · by_cases hjq : j = q
    · have hgp' : ∀ z, T.g p z = xor (z s) (xor b (T.g q z)) := by rw [← hjq]; exact hgp
      have hqI : IndepOf s (T.g q) := hjq ▸ hjI
      have heq' : ∀ z, T.g o z = xor k (decide (xor (z s) (xor b (T.g q z)) = x0 ∧
          T.g q z = y0)) := by
        intro z; rw [heq, hgp']
      have hG := G_form T ho hs hqI heq'
      rcases G_cube T ho hs hG with ⟨k0, hk0⟩ | hcube
      · exact absurd (Or.inl ⟨k0, funext hk0⟩) (T.nt q hqn)
      · have hB5 := G_B5 T ho hs hqI hG
        have hnl : ∀ p' ∈ T.Tt, ∀ b', T.U q ≠ lit p' b' ∧ T.V q ≠ lit p' b' := by
          intro p' hp' b'
          have key : Rd T.toCx p' q → False := by
            intro hrd
            rcases classify T hH hp' with ⟨r, hr⟩ | hao
            · have := hr.2 q hrd
              subst this
              exact hRq ⟨p', hp', hr⟩
            · exact hno p' hp' hao
          exact ⟨fun h => key ⟨hqn, b', Or.inl h⟩, fun h => key ⟨hqn, b', Or.inr h⟩⟩
        have hgoodq' : ∀ c', Good T c' q := fun c' =>
          ⟨hqn, nn_const T ⟨xor (xor y0 !k) c', hcube c'⟩, ho.2.2 q hq, hRq⟩
        rcases lemmaOk T hqn (xor y0 !k) hcube hnl with
            ⟨c', ju, jv, hju, hjv, -, hUj, hVj, hcu, -⟩ | ⟨u, hu, W', k', hgate, hW', hnn, -⟩
        · obtain ⟨e, he, hge, -⟩ := good_below T hH ho (lt_trans hju hq) hcu
          exact ⟨c', e, q, by omega, hge, hgoodq' c'⟩
        · have huR : ¬IsR T u := by
            rintro ⟨t, ht, hut⟩
            obtain ⟨Wu, bu, -, hWuI, hgu⟩ := xor_reader T hH ht hut
            have hW'I : IndepOf t W' := by
              rcases hW' with ⟨p', hp', b', rfl⟩ | ⟨jw, hjw, rfl⟩
              · exact indep_lit (fun h => hp' (by rw [h]; exact ht)) b'
              · exact indep_before T hut hjw
            exact hB5 t ht (indep_xor2 hWuI hW'I hgu hgate)
          exact ⟨false, u, q, by omega, ⟨lt_trans hu hqn, hnn false, ho.2.2 u (by omega), huR⟩,
            hgoodq' false⟩
    · exact ⟨c, j, q, hjq, ⟨lt_trans hjp (lt_trans hp ho.1), nn_const T hcj,
        notX_of_indep T hs hjI, hRj⟩, hgoodq⟩

/-- **Cases (A) and (B)**: unless both inputs of the AND/OR-type first output are readers. -/
theorem caseAB (hH : HSmall T) (hno : ∀ s ∈ T.Tt, ¬AO T s) {o : ℕ} (ho : FirstX T o)
    {c : Bool} {ju jv : ℕ} {x0 y0 k : Bool} (hju : ju < o) (hjv : jv < o) (hne : ju ≠ jv)
    (hcu : ConstOn T.Tt c (T.g ju)) (hcv : ConstOn T.Tt c (T.g jv))
    (heq : ∀ z, T.g o z = xor k (decide (T.g ju z = x0 ∧ T.g jv z = y0)))
    (hnb : ¬(IsR T ju ∧ IsR T jv)) : TwoExtra T := by
  by_cases hRu : IsR T ju
  · have hRv : ¬IsR T jv := fun h => hnb ⟨hRu, h⟩
    exact caseB T hH hno ho hju hjv hcu hcv hRu hRv heq
  · by_cases hRv : IsR T jv
    · refine caseB T hH hno ho hjv hju hcv hcu hRv hRu (x0 := y0) (y0 := x0) (k := k) ?_
      intro z; rw [heq]; simp only [and_comm]
    · exact ⟨c, ju, jv, hne, good_of_const T ho hju hcu hRu, good_of_const T ho hjv hcv hRv⟩

/-- No top output is `k ⊕ [s ⊕ e = x0 ∧ t ⊕ e' = y0]` with `e, e'` given by one function
independent of `s, t` (point-indicator exclusion). -/
theorem indicator_contra {o : ℕ} (ho : FirstX T o) {s t : Fin m} (hs : s ∈ T.Tt) (ht : t ∈ T.Tt)
    (hst : s ≠ t) {E : BF m} (hEs : IndepOf s E) (hEt : IndepOf t E) {b1 b2 x0 y0 k : Bool}
    (heq : ∀ z, T.g o z =
      xor k (decide (xor (z s) (xor b1 (E z)) = x0 ∧ xor (z t) (xor b2 (E z)) = y0))) : False := by
  obtain ⟨w, hw, hws, hwt⟩ := third_top T hs ht
  have hTt := tt_eq T.hT hs ht hw hst (Ne.symm hws) (Ne.symm hwt)
  obtain ⟨k', hk', hko⟩ := isXf_thr ho.2.1
  let zb : Bool → Fin m → Bool := fun β => upd w β (fun _ => false)
  have key : ∀ β a a', decide (k' ≤ a.toNat + a'.toNat + β.toNat) =
      xor k (decide (xor a (xor b1 (E (zb β))) = x0 ∧ xor a' (xor b2 (E (zb β))) = y0)) := by
    intro β a a'
    have h1 := heq (upd s a (upd t a' (zb β)))
    rw [hko, hTt, thrOn_three hst (Ne.symm hws) (Ne.symm hwt)] at h1
    simp only [zb, upd_same, upd_ne (Ne.symm hst), upd_ne hws, upd_ne hwt, upd_ne hst] at h1
    rw [hEs, hEt] at h1
    exact h1
  have k00 := key false false false
  have k01 := key false false true
  have k10 := key false true false
  have k11 := key false true true
  have l00 := key true false false
  have l01 := key true false true
  have l10 := key true true false
  have l11 := key true true true
  revert k00 k01 k10 k11 l00 l01 l10 l11
  generalize E (zb false) = e0
  generalize E (zb true) = e1
  rcases hk' with rfl | rfl | rfl <;>
    cases e0 <;> cases e1 <;> cases b1 <;> cases b2 <;> cases x0 <;> cases y0 <;> cases k <;> simp

/-- **Case (C)**: both inputs singleton readers, `q < p`. -/
theorem caseC (hH : HSmall T) {o : ℕ} (ho : FirstX T o)
    {c : Bool} {p q : ℕ} {x0 y0 k : Bool} (hp : p < o) (hqp : q < p)
    (hcp : ConstOn T.Tt c (T.g p)) (hcq : ConstOn T.Tt c (T.g q)) (hRp : IsR T p)
    (hRq : IsR T q) (heq : ∀ z, T.g o z = xor k (decide (T.g p z = x0 ∧ T.g q z = y0))) :
    TwoExtra T := by
  obtain ⟨s, hs, hsing⟩ := hRp
  obtain ⟨t, ht, htsing⟩ := hRq
  have hst : s ≠ t := by
    rintro rfl
    have := hsing.2 q (rd_of_firstDep T.toCx htsing.1)
    omega
  have hq : q < o := lt_trans hqp hp
  obtain ⟨js, hjs, bs, hgp, hcs, hjsI⟩ := mask_of T hH c hs hsing hcp
  obtain ⟨jt, hjt, bt, hgq, hct, hjtI⟩ := mask_of T hH c ht htsing hcq
  have hjtS : IndepOf s (T.g jt) := indep_before T hsing (by omega)
  have hqS : IndepOf s (T.g q) := indep_before T hsing hqp
  have hjtn : jt < T.n := lt_trans (lt_trans hjt hq) ho.1
  have hjsn : js < T.n := lt_trans (lt_trans hjs hp) ho.1
  -- a reader among the masks reads the third top
  have third : ∀ j u, Sing T u j → j < p → j ≠ q → u ∈ T.Tt → u ≠ s ∧ u ≠ t := by
    intro j u hu hjp hjq _
    refine ⟨?_, ?_⟩
    · rintro rfl
      have := hsing.2 j (rd_of_firstDep T.toCx hu.1)
      omega
    · rintro rfl
      exact hjq (htsing.2 j (rd_of_firstDep T.toCx hu.1))
  by_cases hjsq : js = q
  · -- case 2: impossible
    exfalso
    have hgp' : ∀ z, T.g p z = xor (z s) (xor bs (T.g q z)) := by rw [← hjsq]; exact hgp
    have heq' : ∀ z, T.g o z = xor k (decide (xor (z s) (xor bs (T.g q z)) = x0 ∧
        T.g q z = y0)) := by
      intro z; rw [heq, hgp']
    have hG := G_form T ho hs hqS heq'
    exact G_B5 T ho hs hqS hG t ht (indep_of_xor_form hjtI hgq)
  have hjsnq : js ≠ q := hjsq
  have hjtp : jt ≠ q := by omega
  by_cases hRs : IsR T js
  · obtain ⟨u, hu, husing⟩ := hRs
    obtain ⟨hus, hut⟩ := third js u husing hjs hjsnq hu
    by_cases hRt : IsR T jt
    · -- case 5: both masks read the third top, so they coincide
      obtain ⟨u', hu', hu'sing⟩ := hRt
      obtain ⟨hu's, hu't⟩ := third jt u' hu'sing (by omega) hjtp hu'
      have huu : u' = u := by
        have hTt := tt_eq T.hT hs ht hu hst (Ne.symm hus) (Ne.symm hut)
        rw [hTt] at hu'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
        rcases hu' with h | h | h
        · exact absurd h hu's
        · exact absurd h hu't
        · exact h
      subst huu
      have hjj : jt = js := husing.2 jt (rd_of_firstDep T.toCx hu'sing.1)
      subst hjj
      exfalso
      refine indicator_contra T ho hs ht hst hjsI hjtI (b1 := bs) (b2 := bt) (x0 := x0) (y0 := y0)
        (k := k) ?_
      intro z; rw [heq, hgp, hgq]
    · -- case 3
      obtain ⟨j', hj', hcj', hRj', hXj'⟩ := lemmaU T hH c js ⟨u, hu, husing⟩ hcs
      by_cases hj't : j' = jt
      · exfalso
        subst hj't
        have hTt := tt_eq T.hT hs ht hu hst (Ne.symm hus) (Ne.symm hut)
        apply T.nt j' hjtn
        refine triv_of_topfree T (fun x hx => ?_) hct
        rw [hTt] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hjtS
        · exact hjtI
        · exact indep_before T husing hj'
      · exact ⟨c, j', jt, hj't, ⟨lt_trans hj' hjsn, nn_const T hcj', hXj', hRj'⟩,
          good_of_const T ho (lt_trans hjt hq) hct hRt⟩
  · by_cases hRt : IsR T jt
    · -- case 4
      obtain ⟨u, hu, husing⟩ := hRt
      obtain ⟨hus, hut⟩ := third jt u husing (by omega) hjtp hu
      obtain ⟨j', hj', hcj', hRj', hXj'⟩ := lemmaU T hH c jt ⟨u, hu, husing⟩ hct
      by_cases hj's : j' = js
      · exfalso
        subst hj's
        have hTt := tt_eq T.hT hs ht hu hst (Ne.symm hus) (Ne.symm hut)
        apply T.nt j' hjsn
        refine triv_of_topfree T (fun x hx => ?_) hcs
        rw [hTt] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hjsI
        · exact indep_before T htsing (lt_trans hj' hjt)
        · exact indep_before T husing hj'
      · exact ⟨c, js, j', Ne.symm hj's, good_of_const T ho (lt_trans hjs hp) hcs hRs,
          ⟨lt_trans hj' hjtn, nn_const T hcj', hXj', hRj'⟩⟩
    · -- case 1
      by_cases hjj : js = jt
      · exfalso
        subst hjj
        refine indicator_contra T ho hs ht hst hjsI hjtI (b1 := bs) (b2 := bt) (x0 := x0)
          (y0 := y0) (k := k) ?_
        intro z; rw [heq, hgp, hgq]
      · exact ⟨c, js, jt, hjj, good_of_const T ho (lt_trans hjs hp) hcs hRs,
          good_of_const T ho (lt_trans hjt hq) hct hRt⟩

/-- The AND/OR-type data of the first top output. -/
theorem andData_of {o : ℕ} (ho : FirstX T o)
    (hnl : ∀ p ∈ T.Tt, ∀ b, T.U o ≠ lit p b ∧ T.V o ≠ lit p b)
    (hand : ∃ x0 y0 k : Bool, ∀ a b, T.op o a b = xor k (decide (a = x0 ∧ b = y0))) :
    AndData T o := by
  obtain ⟨x0, y0, k, hk⟩ := hand
  have hi := ho.1
  have hc : ∀ c z, T.g o (Zc T.Tt c z) = c := fun c z => ZcX T.hT ho.2.1 c z
  have hg := T.gate o hi
  have hwU := T.wU o hi
  have hwV := T.wV o hi
  have cU := wclass T hnl (Or.inl rfl) hwU
  have cV := wclass T hnl (Or.inr rfl) hwV
  have gx : ∀ z, T.g o z = xor k (decide (T.U o z = x0 ∧ T.V o z = y0)) := by
    intro z; rw [hg]; exact hk _ _
  have hconst : ∀ z, T.U o (Zc T.Tt (xor k true) z) = x0 ∧
      T.V o (Zc T.Tt (xor k true) z) = y0 := by
    intro z
    have := hc (xor k true) z
    rw [gx] at this
    have hd : decide (T.U o (Zc T.Tt (xor k true) z) = x0 ∧
        T.V o (Zc T.Tt (xor k true) z) = y0) = true := by
      revert this
      generalize decide (T.U o (Zc T.Tt (xor k true) z) = x0 ∧
        T.V o (Zc T.Tt (xor k true) z) = y0) = d
      cases d <;> cases k <;> simp
    exact of_decide_eq_true hd
  have hdU : ∃ ju < o, T.U o = T.g ju := by
    rcases cU with ⟨k0, hk0⟩ | ⟨p, hp, b, hb⟩ | h
    · exfalso
      refine deg_bad T.toCx hi hwV (fun v => xor k (decide (k0 = x0 ∧ v = y0))) ?_
      rw [hg]; funext z; rw [hk]; simp [hk0]
    · exfalso
      apply not_constOn_lit hp b (c := xor k true)
      refine ⟨x0, fun z => ?_⟩
      rw [← hb]; exact (hconst z).1
    · exact h
  have hdV : ∃ jv < o, T.V o = T.g jv := by
    rcases cV with ⟨k0, hk0⟩ | ⟨p, hp, b, hb⟩ | h
    · exfalso
      refine deg_bad T.toCx hi hwU (fun u => xor k (decide (u = x0 ∧ k0 = y0))) ?_
      rw [hg]; funext z; rw [hk]; simp [hk0]
    · exfalso
      apply not_constOn_lit hp b (c := xor k true)
      refine ⟨y0, fun z => ?_⟩
      rw [← hb]; exact (hconst z).2
    · exact h
  obtain ⟨ju, hju, hUj⟩ := hdU
  obtain ⟨jv, hjv, hVj⟩ := hdV
  have hne : ju ≠ jv := by
    rintro rfl
    refine deg_bad T.toCx hi hwU (fun u => xor k (decide (u = x0 ∧ u = y0))) ?_
    rw [hg]; funext z; simp only [hk, hUj, hVj]
  refine ⟨xor k true, ju, jv, x0, y0, k, hju, hjv, hne, ⟨x0, fun z => ?_⟩, ⟨y0, fun z => ?_⟩, ?_⟩
  · rw [← hUj]; exact (hconst z).1
  · rw [← hVj]; exact (hconst z).2
  · intro z; rw [gx, hUj, hVj]

theorem two_extra (hH : HSmall T) (hno : ∀ s ∈ T.Tt, ¬AO T s) {o : ℕ} (ho : FirstX T o)
    (hd : AndData T o) : TwoExtra T := by
  obtain ⟨c, ju, jv, x0, y0, k, hju, hjv, hne, hcu, hcv, heq⟩ := hd
  by_cases hb : IsR T ju ∧ IsR T jv
  · rcases lt_or_gt_of_ne hne with h | h
    · refine caseC T hH ho hjv h hcv hcu hb.2 hb.1 (x0 := y0) (y0 := x0) (k := k) ?_
      intro z; rw [heq]; simp only [and_comm]
    · exact caseC T hH ho hju h hcu hcv hb.1 hb.2 heq
  · exact caseAB T hH hno ho hju hjv hne hcu hcv heq hb

theorem card_eight {a b c d e f g h : ℕ} (hl : [a, b, c, d, e, f, g, h].Nodup) :
    ({a, b, c, d, e, f, g, h} : Finset ℕ).card = 8 := by
  have := List.toFinset_card_of_nodup hl
  simpa using this

/-- **Eight non-new indices** in THETA0 when the first top output is AND/OR-type. -/
theorem theta0_and_eight (hH : HSmall T) (hno : ∀ s ∈ T.Tt, ¬AO T s) {o : ℕ}
    (ho : FirstX T o)
    (hand : ∃ x0 y0 k : Bool, ∀ a b, T.op o a b = xor k (decide (a = x0 ∧ b = y0))) :
    ∃ c, ∃ I : Finset ℕ, I.card = 8 ∧ ∀ i ∈ I, i < T.n ∧ NonNew T.g (Zc T.Tt c) i := by
  have hnl := hnl_of T hH ho.1 (fun s hs => B5X T hs ho.2.1) (fun s hs h => absurd h (hno s hs))
  obtain ⟨c, x, y, hxy, ⟨hx, hnx, hxX, hxR⟩, ⟨hy, hny, hyX, hyR⟩⟩ :=
    two_extra T hH hno ho (andData_of T ho hnl hand)
  have hsing : ∀ s ∈ T.Tt, ∃ r, Sing T s r := fun s hs =>
    (classify T hH hs).resolve_right (hno s hs)
  obtain ⟨s0, hs0⟩ : T.Tt.Nonempty := Finset.card_pos.1 (by rw [T.hT]; omega)
  obtain ⟨s1, s2, h01, h02, h12, hTt⟩ := triple T.hT hs0
  have hs1 : s1 ∈ T.Tt := by rw [hTt]; simp
  have hs2 : s2 ∈ T.Tt := by rw [hTt]; simp
  obtain ⟨r0, hr0⟩ := hsing s0 hs0
  obtain ⟨r1, hr1⟩ := hsing s1 hs1
  obtain ⟨r2, hr2⟩ := hsing s2 hs2
  have d01 : r0 ≠ r1 := fun h => sing_ne T hH hs0 hs1 h01 hr0 (h ▸ hr1)
  have d02 : r0 ≠ r2 := fun h => sing_ne T hH hs0 hs2 h02 hr0 (h ▸ hr2)
  have d12 : r1 ≠ r2 := fun h => sing_ne T hH hs1 hs2 h12 hr1 (h ▸ hr2)
  have xA := T.iA_ne_iM
  have xB := T.iA_ne_iO
  have xC := T.iM_ne_iO
  have ne_of : ∀ {s r}, s ∈ T.Tt → Sing T s r → r ≠ T.iA ∧ r ≠ T.iM ∧ r ≠ T.iO := by
    intro s r hs hr
    have h := rX T hH hs hr
    refine ⟨fun e => h ?_, fun e => h ?_, fun e => h ?_⟩
    · rw [e]; exact Or.inl T.hiA.2
    · rw [e]; exact Or.inr (Or.inl T.hiM.2)
    · rw [e]; exact Or.inr (Or.inr T.hiO.2)
  obtain ⟨a0, a1, a2⟩ := ne_of hs0 hr0
  obtain ⟨b0, b1, b2⟩ := ne_of hs1 hr1
  obtain ⟨e0, e1, e2⟩ := ne_of hs2 hr2
  have notX : ∀ {j}, ¬IsXf T.Tt (T.g j) → j ≠ T.iA ∧ j ≠ T.iM ∧ j ≠ T.iO := fun hX =>
    ⟨fun e => hX (by rw [e]; exact Or.inl T.hiA.2),
      fun e => hX (by rw [e]; exact Or.inr (Or.inl T.hiM.2)),
      fun e => hX (by rw [e]; exact Or.inr (Or.inr T.hiO.2))⟩
  have notR : ∀ {j}, ¬IsR T j → j ≠ r0 ∧ j ≠ r1 ∧ j ≠ r2 := fun hR =>
    ⟨fun e => hR ⟨s0, hs0, e ▸ hr0⟩, fun e => hR ⟨s1, hs1, e ▸ hr1⟩,
      fun e => hR ⟨s2, hs2, e ▸ hr2⟩⟩
  obtain ⟨xa, xb, xc⟩ := notX hxX
  obtain ⟨ya, yb, yc⟩ := notX hyX
  obtain ⟨x0, x1, x2⟩ := notR hxR
  obtain ⟨y0, y1, y2⟩ := notR hyR
  refine ⟨c, {T.iA, T.iM, T.iO, r0, r1, r2, x, y}, card_eight ?_, ?_⟩
  · simp [List.nodup_cons, xA, xB, xC, a0.symm, b0.symm, e0.symm, xa.symm, a1.symm, b1.symm,
      e1.symm, xb.symm, a2.symm, b2.symm, e2.symm, xc.symm, d01, d02, d12, x0.symm, x1.symm,
      x2.symm, ya.symm, yb.symm, yc.symm, y0.symm, y1.symm, y2.symm, hxy]
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨T.hiA.1, nn_X T c T.hiA.1 (Or.inl T.hiA.2)⟩
    · exact ⟨T.hiM.1, nn_X T c T.hiM.1 (Or.inr (Or.inl T.hiM.2))⟩
    · exact ⟨T.hiO.1, nn_X T c T.hiO.1 (Or.inr (Or.inr T.hiO.2))⟩
    · exact ⟨hr0.1.1, nn_sing T c hs0 hr0⟩
    · exact ⟨hr1.1.1, nn_sing T c hs1 hr1⟩
    · exact ⟨hr2.1.1, nn_sing T c hs2 hr2⟩
    · exact ⟨hx, hnx⟩
    · exact ⟨hy, hny⟩

end

end Theta
end SortVsCheck
