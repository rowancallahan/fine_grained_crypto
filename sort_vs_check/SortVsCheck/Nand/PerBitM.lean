module

public import SortVsCheck.Nand.BitKill

/-!
# SIDE STATEMENT (NAND basis): three non-atom deaths per bit of the removed key

Abstract lemma `M_kill_three`: in a NAND-closed family `S`, fixing a variable `t := 0` loses at
least three non-atom members whenever

* `f0 ∈ S` is not an atom and becomes the constant `0`,
* some wire `f1`, that is not the projection `x_t`, changes between two points that differ only
  in `t` while `f0` does not.

The dying members are `f0` and two distinct members that become the constant `1`.  Proof: the
two wires of `f0 = NAND a b` become `1`; each is the constant `1` or a non-atom member that
becomes `1` ("dead").  If there were only one dead member `c`, then `f0 = ¬c`, and (by induction
over the family) every member depends on `t` only through `c`, hence through `f0`; this
contradicts the pair of points.

Concrete use: bit `j` of the last key of a sorter family (`nand_step_kill`), then
`NandBitKill (fun _ _ => 3) 0` and the unconditional NAND bound
`5w - 1 + 3w(n-2)` for `n ≥ 2` keys of `w` bits.
-/

@[expose] public section

namespace SortVsCheck.Nand
open Cslib.Circuits SortVsCheck BlockZero

open scoped Classical

/-- Non-atom member that becomes the constant `1` under `t := 0`. -/
def DeadAt {m : ℕ} (t : Fin m) (r : BF m) : Prop := ¬ Atom r ∧ ∀ z, r (upd t false z) = true

theorem atom_eq_true_of_img {m : ℕ} {t : Fin m} {x : BF m} (hx : Atom x)
    (h : ∀ z, x (upd t false z) = true) : x = fun _ => true := by
  rcases hx with ⟨b, rfl⟩ | ⟨p, rfl⟩
  · funext z; exact h z
  · exfalso
    have := h (fun _ => false)
    beta_reduce at this
    by_cases hp : p = t
    · subst hp; simp at this
    · rw [upd_ne hp] at this; simp at this

/-- If only one member dies to `1`, every member depends on `t` only through it. -/
theorem conduit {m : ℕ} (t : Fin m) (u : BF m) {S : Finset (BF m)} (hS : NSL S) :
    (∀ r ∈ S, DeadAt t r → r = u) →
      ∀ x ∈ S, ∀ z c, u z = u (upd t c z) → x z = x (upd t c z) := by
  induction hS with
  | empty => intro _ x hx; simp at hx
  | @step S0 p q h0 hp hq ih =>
    intro hu
    have hu0 : ∀ r ∈ S0, DeadAt t r → r = u := fun r hr => hu r (Finset.mem_insert_of_mem hr)
    have ih' := ih hu0
    have wire : ∀ y, IsWire S0 y → y = (fun w => w t) ∨
        ∀ z c, u z = u (upd t c z) → y z = y (upd t c z) := by
      intro y hy
      rcases hy with (⟨b, rfl⟩ | ⟨s, rfl⟩) | hy
      · exact Or.inr fun z c _ => rfl
      · by_cases hs : s = t
        · subst hs; exact Or.inl rfl
        · exact Or.inr fun z c _ => by simp [upd_ne hs]
      · exact Or.inr (ih' y hy)
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · intro z c hz
      by_cases hxu : nd p q = u
      · rw [hxu]; exact hz
      · have hd : (∀ z, nd p q (upd t false z) = true) →
            nd p q z = nd p q (upd t c z) := by
          intro hd
          have hat : Atom (nd p q) := by
            by_contra hna
            exact hxu (hu _ (Finset.mem_insert_self _ _) ⟨hna, hd⟩)
          rw [atom_eq_true_of_img hat hd]
        rcases wire p hp with rfl | hpW
        · exact hd (fun z => by simp [nd])
        · rcases wire q hq with rfl | hqW
          · exact hd (fun z => by simp [nd])
          · simp only [nd]
            rw [hpW z c hz, hqW z c hz]
    · exact ih' x hx

theorem M_kill_three {m : ℕ} (t : Fin m) {S : Finset (BF m)} (hS : NSL S) {f0 f1 : BF m}
    (hf0 : f0 ∈ S) (hna : ¬ Atom f0) (hc : ∀ z, f0 (upd t false z) = false)
    (hf1 : IsWire S f1) (hf1t : f1 ≠ fun z => z t) (z0 : Fin m → Bool)
    (hz0 : f0 z0 = f0 (upd t false z0)) (hz1 : f1 z0 ≠ f1 (upd t false z0)) :
    M (S.image (precomp (upd t false))) + 3 ≤ M S := by
  obtain ⟨a, b, ha, hb, he⟩ := nandNsl_mem hS hf0
  have hab : ∀ z, a (upd t false z) = true ∧ b (upd t false z) = true := by
    intro z
    have := hc z
    rw [he] at this
    simpa [nd] using this
  have wires : ∀ y, IsWire S y → (∀ z, y (upd t false z) = true) →
      y = (fun _ => true) ∨ (y ∈ S ∧ DeadAt t y) := by
    intro y hy hyt
    by_cases hya : Atom y
    · exact Or.inl (atom_eq_true_of_img hya hyt)
    · exact Or.inr ⟨hy.resolve_left hya, hya, hyt⟩
  have hex : ∃ c ∈ S, DeadAt t c ∧ (a = c ∨ b = c) := by
    rcases wires a ha (fun z => (hab z).1) with h1 | ⟨h1, h1d⟩
    · rcases wires b hb (fun z => (hab z).2) with h2 | ⟨h2, h2d⟩
      · exfalso; apply hna; left
        exact ⟨false, by rw [he, h1, h2]; funext z; simp [nd]⟩
      · exact ⟨b, h2, h2d, Or.inr rfl⟩
    · exact ⟨a, h1, h1d, Or.inl rfl⟩
  obtain ⟨c, hcS, hcd, hcab⟩ := hex
  have two : ∃ r1 ∈ S, ∃ r2 ∈ S, DeadAt t r1 ∧ DeadAt t r2 ∧ r1 ≠ r2 := by
    by_contra hcon
    have hu : ∀ r ∈ S, DeadAt t r → r = c := by
      intro r hr hrd
      by_contra hne
      exact hcon ⟨r, hr, c, hcS, hrd, hcd, hne⟩
    have cw := conduit t c hS hu
    have hct : c ≠ fun _ => true := fun h => hcd.1 (Or.inl ⟨true, h⟩)
    have ha' : a = (fun _ => true) ∨ a = c := by
      rcases wires a ha (fun z => (hab z).1) with h | ⟨h1, h1d⟩
      · exact Or.inl h
      · exact Or.inr (hu a h1 h1d)
    have hb' : b = (fun _ => true) ∨ b = c := by
      rcases wires b hb (fun z => (hab z).2) with h | ⟨h1, h1d⟩
      · exact Or.inl h
      · exact Or.inr (hu b h1 h1d)
    have hf0c : ∀ z, f0 z = !(c z) := by
      intro z
      rw [he]
      rcases ha' with h1 | h1 <;> rcases hb' with h2 | h2
      · exfalso
        rcases hcab with h3 | h3
        · exact hct (h3.symm.trans h1)
        · exact hct (h3.symm.trans h2)
      · rw [h1, h2]; simp [nd]
      · rw [h1, h2]; simp [nd]
      · rw [h1, h2]; simp [nd]
    have hcz : c z0 = c (upd t false z0) := by
      have := hz0
      rw [hf0c, hf0c] at this
      simpa using this
    have wf : f1 z0 = f1 (upd t false z0) := by
      rcases hf1 with (⟨b, rfl⟩ | ⟨s, rfl⟩) | hm
      · rfl
      · by_cases hs : s = t
        · subst hs; exact absurd rfl hf1t
        · simp [upd_ne hs]
      · exact cw f1 hm z0 false hcz
    exact hz1 wf
  obtain ⟨r1, hr1, r2, hr2, hd1, hd2, h12⟩ := two
  have hne : ∀ r, DeadAt t r → f0 ≠ r := by
    intro r hr h
    have := hr.2 (fun _ => false)
    rw [← h, hc] at this
    simp at this
  have hT := M_image_add_le (upd t false) (upd_atom t false) S {f0, r1, r2}
    (by
      intro f hf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl <;> assumption)
    (by
      intro f hf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl
      · exact hna
      · exact hd1.1
      · exact hd2.1)
    (by
      intro f hf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl
      · exact Or.inl ⟨false, funext fun z => hc z⟩
      · exact Or.inl ⟨true, funext fun z => hd1.2 z⟩
      · exact Or.inl ⟨true, funext fun z => hd2.2 z⟩)
  have hcard : ({f0, r1, r2} : Finset (BF m)).card = 3 :=
    Finset.card_eq_three.2 ⟨f0, r1, r2, hne r1 hd1, hne r2 hd2, h12, rfl⟩
  omega

/-! ### The concrete step -/

theorem nand_step_kill {n w : ℕ} (hn : 2 ≤ n)
    {F : (Fin ((n + 1) * w) → Bool) → Fin ((n + 1) * w) → Bool} (hF : IsSort F)
    {S : Finset (BF ((n + 1) * w))} (hS : NSL S) (hW : ∀ p, IsWire S (fun z => F z p))
    {j : ℕ} (hj : j < w) :
    M ((S.image (precomp (zeroOn (Tj n w j)))).image
        (precomp (upd (pos (Fin.last n) ⟨j, hj⟩) false))) + 3 ≤
      M (S.image (precomp (zeroOn (Tj n w j)))) := by
  set e : (Fin ((n + 1) * w) → Bool) → Fin ((n + 1) * w) → Bool := zeroOn (Tj n w j) with he
  let jj : Fin w := ⟨j, hj⟩
  let i0 : Fin (n + 1) := 0
  let i1 : Fin (n + 1) := ⟨1, by omega⟩
  have hi0 : (i0 : ℕ) = 0 := rfl
  have hi1 : (i1 : ℕ) = 1 := rfl
  have h0L : i0 ≠ (Fin.last n) := fun h => by
    have := congrArg Fin.val h; simp [i0] at this; omega
  have h1L : i1 ≠ (Fin.last n) := fun h => by
    have := congrArg Fin.val h; simp [i1] at this; omega
  have h10 : i1 ≠ i0 := fun h => by
    have := congrArg Fin.val h; simp [i1, i0] at this
  have hts : pos (Fin.last n) jj ≠ pos i0 jj := fun h => h0L (pos_injective h).1.symm
  have epj : ∀ z i, e z (pos i jj) = z (pos i jj) := by
    intro z i
    simp [he, zeroOn_Tj_pos, jj]
  have eK : ∀ z (i : Fin (n + 1)), i ≠ (Fin.last n) → ∀ l, e z (pos i l) = z (pos i l) := by
    intro z i hi l
    simp [he, zeroOn_Tj_pos, hi]
  have hzK : ∀ z (i : Fin (n + 1)), i ≠ (Fin.last n) → (∀ l, z (pos i l) = false) →
      Zp j (key (e z) i) := by
    intro z i hi hz k _
    change e z (pos i k) = false
    rw [eK z i hi, hz]
  have hzL : ∀ z, z (pos (Fin.last n) jj) = false → Zp j (key (e z) (Fin.last n)) := by
    intro z hz k hk
    change e z (pos (Fin.last n) k) = false
    simp only [he, zeroOn_Tj_pos, true_and]
    by_cases hkj : (k : ℕ) < j
    · simp [hkj]
    · have : k = jj := Fin.ext (by simp only [jj]; omega)
      subst this
      simp [hz]
  have F0const : ∀ z, F (e (upd (pos (Fin.last n) jj) false z)) (pos i0 jj) = false := fun z =>
    hF.bit_zero_of_one _ hj (Fin.last n) i0 (hzL _ (by simp)) hi0
  let z2 : Fin ((n + 1) * w) → Bool := fun p => decide (∀ l, p ≠ pos i0 l)
  have z2_0 : ∀ l, z2 (pos i0 l) = false := fun l => by simp [z2]
  have z2_ne : ∀ i, i ≠ i0 → ∀ l, z2 (pos i l) = true := by
    intro i hi l
    simp only [z2, decide_eq_true_eq]
    intro l' h
    exact hi (pos_injective h).1
  let A := upd (pos i0 jj) true z2
  have hA : ∀ i, A (pos i jj) = true := by
    intro i
    simp only [A, upd_pos]
    by_cases hi : i = i0
    · simp [hi]
    · simp [hi, z2_ne i hi]
  have hf0A : F (e A) (pos i0 jj) = true := hF.all_true _ jj (fun i => by rw [epj, hA]) i0
  have hf0s : F (e (upd (pos i0 jj) false A)) (pos i0 jj) = false := by
    refine hF.bit_zero_of_one _ hj i0 i0 (hzK _ i0 h0L fun l => ?_) hi0
    simp only [A, upd_pos]
    by_cases hl : l = jj
    · simp [hl]
    · simp [hl, z2_0]
  have hf0z2 : F (e z2) (pos i0 jj) = false :=
    hF.bit_zero_of_one _ hj i0 i0 (hzK _ i0 h0L z2_0) hi0
  set f0 : BF ((n + 1) * w) := fun z => F (e z) (pos i0 jj) with hf0
  have hf0T : ¬Triv f0 := fun hT =>
    triv_dep_unique hT hts (z := A) (z' := A) (c := false) (c' := false)
      (by change F (e (upd (pos (Fin.last n) jj) false A)) _ ≠ F (e A) _
          rw [F0const, hf0A]; simp)
      (by change F (e (upd (pos i0 jj) false A)) _ ≠ F (e A) _
          rw [hf0s, hf0A]; simp)
  set f1 : BF ((n + 1) * w) := fun z => F (e z) (pos i1 jj) with hf1
  have hf1_false : F (e (upd (pos (Fin.last n) jj) false z2)) (pos i1 jj) = false := by
    refine hF.bit_zero_of_two _ hj (Fin.last n) i0 i1 h0L.symm (hzL _ (by simp))
      (hzK _ i0 h0L fun l => ?_) hi1
    rw [upd_ne (fun h => h0L (pos_injective h).1)]
    exact z2_0 l
  have hf1_true : F (e z2) (pos i1 jj) = true :=
    hF.bit_one_true _ jj i0 i1 hi1 (fun l => by rw [eK _ _ h0L]; exact z2_0 l)
      (fun i hi => by rw [epj]; exact z2_ne i hi jj)
  let Y : Fin ((n + 1) * w) → Bool := fun p => decide (∀ l, p ≠ pos i0 l ∧ p ≠ pos i1 l)
  have Y_0 : ∀ l, Y (pos i0 l) = false := fun l => by simp [Y]; exact ⟨l, by simp⟩
  have Y_1 : ∀ l, Y (pos i1 l) = false := fun l => by simp [Y]; exact ⟨l, by simp⟩
  have Y_ne : ∀ i, i ≠ i0 → i ≠ i1 → ∀ l, Y (pos i l) = true := by
    intro i hi hi' l
    simp only [Y, decide_eq_true_eq]
    intro l'
    exact ⟨fun h => hi (pos_injective h).1, fun h => hi' (pos_injective h).1⟩
  have hfY : F (e Y) (pos i1 jj) = false :=
    hF.bit_zero_of_two _ hj i0 i1 i1 h10.symm (hzK _ i0 h0L Y_0) (hzK _ i1 h1L Y_1) hi1
  have hw0 := isWire_cmp e (zeroOn_atom (Tj n w j)) (hW (pos i0 jj))
  have hw1 := isWire_cmp e (zeroOn_atom (Tj n w j)) (hW (pos i1 jj))
  have hf0mem : f0 ∈ S.image (precomp e) := hw0.resolve_left fun ha => hf0T (atom_triv ha)
  refine M_kill_three (pos (Fin.last n) jj) (nandNsl_cmp e (zeroOn_atom _) hS) hf0mem
    (fun ha => hf0T (atom_triv ha)) (fun z => F0const z) hw1 ?_ z2 ?_ ?_
  · intro h
    have := congrFun h Y
    change F (e Y) (pos i1 jj) = Y (pos (Fin.last n) jj) at this
    rw [hfY, Y_ne _ h0L.symm h1L.symm jj] at this
    simp at this
  · change F (e z2) (pos i0 jj) = F (e (upd (pos (Fin.last n) jj) false z2)) (pos i0 jj)
    rw [hf0z2, F0const]
  · change F (e z2) (pos i1 jj) ≠ F (e (upd (pos (Fin.last n) jj) false z2)) (pos i1 jj)
    rw [hf1_true, hf1_false]; simp

/-! ### Per-bit kill in the `BitBound` framework -/

theorem nandBitKill_three_M : NandBitKill (fun _ _ => 3) 0 := by
  intro n w j B hn _ hj h S F hF hS hW
  have h1 := h S F hF hS hW
  have hs := nand_step_kill hn hF hS hW (j := j) hj
  have e : (S.image (precomp (zeroOn (Tj n w j)))).image
      (precomp (upd (pos (Fin.last n) ⟨j, hj⟩) false)) =
      S.image (precomp (zeroOn (Tj n w (j + 1)))) := by
    rw [Finset.image_image]
    congr 1
    funext f y
    simp only [Function.comp, precomp]
    rw [zeroOn_Tj_upd]
  rw [e] at hs
  change B ≤ _ at h1
  have h1' : B ≤ M (S.image (precomp (zeroOn (Tj n w (j + 1))))) := h1
  have : M (S.image (precomp (zeroTop n w j))) ≥ _ := hs
  change B + 3 ≤ M (S.image (precomp (zeroOn (Tj n w j))))
  omega

/-- General telescoping: one more key costs `Σ_{j<w} c w j` more functions. -/
theorem nandFamBound_succ_of_bitKill {c : ℕ → ℕ → ℕ} {w0 : ℕ} (hk : NandBitKill c w0)
    {n w B : ℕ} (hn : 2 ≤ n) (hw : w0 ≤ w) (hB : NandFamBound n w B) :
    NandFamBound (n + 1) w (B + ∑ j ∈ Finset.range w, c w j) := by
  have := bitBound_down hk hn hw hB w le_rfl
  rw [Nat.sub_self, ← Finset.range_eq_Ico] at this
  exact bitBound_zero.1 this

/-- **One more key costs `3 * w` more NAND functions** (`n ≥ 2`). -/
theorem nandKeyStep {n w B : ℕ} (hn : 2 ≤ n) (hB : NandFamBound n w B) :
    NandFamBound (n + 1) w (B + 3 * w) := by
  have := nandFamBound_succ_of_bitKill nandBitKill_three_M hn (Nat.zero_le w) hB
  simpa [Finset.sum_const, mul_comm] using this

theorem nandFamBound_iter_three {w : ℕ} (hw : 1 ≤ w) :
    ∀ k : ℕ, NandFamBound (2 + k) w (5 * w - 1 + k * (3 * w))
  | 0 => by simpa using nandFamBound_two hw
  | k + 1 => by
    have := nandKeyStep (n := 2 + k) (by omega) (nandFamBound_iter_three hw k)
    rw [show 2 + (k + 1) = 2 + k + 1 by omega,
      show 5 * w - 1 + (k + 1) * (3 * w) = 5 * w - 1 + k * (3 * w) + 3 * w by ring]
    exact this

/-- **Unconditional.** Every NAND sorter on `n ≥ 2` keys of `w ≥ 1` bits has at least
`5w - 1 + 3w(n-2)` gates, i.e. `3nw ≤ size + w + 1`. -/
theorem nand_sorter_perbit_M {n w : ℕ} (hn : 2 ≤ n) (hw : 1 ≤ w)
    (C : Circuit nandSig (n * w) (n * w)) (hC : Sorts nandI C) :
    3 * n * w ≤ C.size + w + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 + k := ⟨n - 2, by omega⟩
  have hb := size_of_nandFamBound (nandFamBound_iter_three hw k) C hC
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  rw [show 5 * (v + 1) - 1 = 5 * v + 4 by omega] at hb
  nlinarith

theorem nandFamBound_four_eight_three : NandFamBound 4 8 87 := by
  have h3 := nandKeyStep (n := 2) (by norm_num) (nandFamBound_two (w := 8) (by norm_num))
  have h4 := nandKeyStep (n := 3) (by norm_num) h3
  simpa using h4

theorem nand_sorter_four_eight_87 (C : Circuit nandSig (4 * 8) (4 * 8)) (hC : Sorts nandI C) :
    87 ≤ C.size :=
  size_of_nandFamBound nandFamBound_four_eight_three C hC

end SortVsCheck.Nand
