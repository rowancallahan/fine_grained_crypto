import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Ring.Parity
import OAIMin.LinearAlgebra.MatrixExponent.Coloring.Vector
import OAIMin.LinearAlgebra.MatrixExponent.Batcher
import OAIMin.LinearAlgebra.MatrixExponent.Tagged.Array
import OAIMin.LinearAlgebra.MatrixExponent.Lookup.Scan
import OAIMin.LinearAlgebra.MatrixExponent.Control.Named

section
/-!
# Alternating colours on paired edges

The two endpoint involutions share their fixed points. On the remaining
edges each alternating cycle splits into two disjoint orbits of the
two-step permutation. Comparing the least indices of the two orbits
chooses one of the two possible colourings.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Coloring

open Function

variable {α : Type}

variable {h : ℕ}
variable {L R : Fin (2 ^ h) → Fin (2 ^ h)}

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

section
/-!
# Pairing adjacent active edges

After sorting, the active edges incident to any initial segment of
vertices form a prefix. Its length is even, so adjacent pairs never
straddle a change of vertex or the end of the active region.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Coloring

variable {h k : ℕ}

def permutation (f : Fin (2 ^ h) → Fin (2 ^ k)) (a : Fin (2 ^ h) → Bool) :=
  Tuple.sort (fun i => toLex (!a i, toLex (f i, i)))

variable {f : Fin (2 ^ h) → Fin (2 ^ k)}
variable {a : Fin (2 ^ h) → Bool}

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

section
/-! # Polynomial overhead for compositions and parallel operations -/

namespace OAI.LinearAlgebra.MatrixExponent.Coloring

variable {F : Type}
variable [Field F]
variable {h k c d : ℕ}
variable {A D E : Format}
variable {f : A.obj → D.obj}

private theorem grow (h k c : ℕ) :
    100 * (2 ^ h * (100 + k) ^ c) ≤ 2 ^ h * (100 + k) ^ (c + 1) := by
  rw [mul_comm 100, pow_succ, ← mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

namespace Cheap

theorem mono (hf : Cheap F h k A D f c) (le : c ≤ d) : Cheap F h k A D f d := by
  obtain ⟨m, hf, hm⟩ := hf
  exact ⟨m, hf, hm.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) le))⟩

theorem widen {l : ℕ} (hf : Cheap F h k A D f c) (le : k ≤ l) : Cheap F h l A D f c := by
  obtain ⟨m, hf, hm⟩ := hf
  exact ⟨m, hf, hm.trans (by gcongr)⟩

theorem comp {g : D.obj → E.obj} (hf : Cheap F h k A D f c) (hg : Cheap F h k D E g d) :
    Cheap F h k A E (g ∘ f) (max c d + 1) := by
  obtain ⟨m, hf, hm⟩ := hf.mono (le_max_left c d)
  obtain ⟨n, hg, hn⟩ := hg.mono (le_max_right c d)
  exact ⟨_, hf.comp hg, le_trans (by omega) (grow h k (max c d))⟩

theorem pair {g : A.obj → E.obj} (hf : Cheap F h k A D f c) (hg : Cheap F h k A E g d) :
    Cheap F h k A (.pair D E) (fun x => (f x, g x)) (max c d + 1) := by
  obtain ⟨m, hf, hm⟩ := hf.mono (le_max_left c d)
  obtain ⟨n, hg, hn⟩ := hg.mono (le_max_right c d)
  refine ⟨_, hf.pair hg, le_trans ?_ (grow h k (max c d))⟩
  rw [Format.width_pair]
  omega

theorem id (F : Type) [Field F] (ha : A.width ≤ 2 ^ h * (100 + k) ^ c) :
    Cheap F h k A A _root_.id (c + 1) :=
  ⟨_, Circuit.id F A, le_trans (by omega) (grow h k c)⟩

theorem const (F : Type) [Field F] (ha : A.width ≤ 2 ^ h * (100 + k) ^ c)
    (hd : D.width ≤ 2 ^ h * (100 + k) ^ c) (x : D.obj) :
    Cheap F h k A D (fun _ => x) (c + 1) := by
  have t : Install.Depends (fun _ : A.pins → Bool => D.code x) 0 :=
    fun _ => ⟨∅, by simp, fun _ _ _ => rfl⟩
  refine ⟨_, t.bnet F, le_trans ?_ (grow h k c)⟩
  change A.width + D.width + (A.width + 16 * D.width) ≤ _
  omega

theorem project (F : Type) [Field F] (ha : A.width ≤ 2 ^ h * (100 + k) ^ c)
    (hd : D.width ≤ 2 ^ h * (100 + k) ^ c) (e : D.pins → A.pins)
    (he : ∀ x i, D.code (f x) i = A.code x (e i)) : Cheap F h k A D f (c + 1) :=
  ⟨_, Circuit.project e he, le_trans (by omega) (grow h k c)⟩

theorem fst {f : A.obj → D.obj × E.obj} (hf : Cheap F h k A (.pair D E) f c) :
    Cheap F h k A D (fun x => (f x).1) (c + 1) := by
  obtain ⟨m, hf, hm⟩ := hf
  have hp := Circuit.project (F := F) (A := .pair D E) (D := D) (f := Prod.fst) Sum.inl
    (fun _ _ => rfl)
  refine ⟨_, hf.comp hp, le_trans ?_ (grow h k c)⟩
  simp only [Format.width_pair] at hm ⊢
  omega

theorem snd {f : A.obj → D.obj × E.obj} (hf : Cheap F h k A (.pair D E) f c) :
    Cheap F h k A E (fun x => (f x).2) (c + 1) := by
  obtain ⟨m, hf, hm⟩ := hf
  have hp := Circuit.project (F := F) (A := .pair D E) (D := E) (f := Prod.snd) Sum.inr
    (fun _ _ => rfl)
  refine ⟨_, hf.comp hp, le_trans ?_ (grow h k c)⟩
  simp only [Format.width_pair] at hm ⊢
  omega

theorem map (f : B h → A.obj → D.obj) (hf : ∀ i, Cheap F 0 k A D (f i) c) :
    Cheap F h k (.vec h A) (.vec h D) (fun x i => f i (x i)) c := by
  let m := (100 + k) ^ c - (A.width + D.width)
  have hc (i) : Circuit F A D (f i) m := by
    obtain ⟨_, hh, hm⟩ := hf i
    exact hh.mono (by simp [m] at *; omega)
  refine ⟨_, Circuit.map f hc, ?_⟩
  obtain ⟨_, _, hm⟩ := hf 0
  simp only [Format.width_vec, ← mul_add]
  exact Nat.mul_le_mul_left _ (by simp [m] at *; omega)

theorem zip {B : Format} {f : A.obj → (Coloring.B h → D.obj) × (Coloring.B h → B.obj)}
    (hf : Cheap F h k A (.pair (.vec h D) (.vec h B)) f c) :
    Cheap F h k A (.vec h (.pair D B)) (fun x i => ((f x).1 i, (f x).2 i)) (c + 1) := by
  let g (y : (Coloring.B h → D.obj) × (Coloring.B h → B.obj)) (i : Coloring.B h) := (y.1 i, y.2 i)
  have hz := Circuit.project (F := F) (A := .pair (.vec h D) (.vec h B))
    (D := .vec h (.pair D B)) (f := g) (Equiv.prodSumDistrib _ _ _)
    (by rintro x ⟨i, j | j⟩ <;> rfl)
  obtain ⟨_, hf, hm⟩ := hf
  refine ⟨_, hf.comp hz, le_trans ?_ (grow h k c)⟩
  simp only [Format.width_vec, Format.width_pair, mul_add] at hm ⊢
  omega

theorem iterate {f : A.obj → A.obj} (hf : Cheap F h k A A f c) {r : ℕ} (hr : r ≤ k) :
    Cheap F h k A A (f^[r]) (c + 1) := by
  obtain ⟨m, hf, hm⟩ := hf
  have it (r : ℕ) : Circuit F A A (f^[r]) (A.width + r * m) := by
    induction r with
    | zero => simpa using Circuit.id F A
    | succ r ih =>
      rw [Function.iterate_succ', Nat.succ_mul, ← Nat.add_assoc]
      exact ih.comp hf
  refine ⟨_, it r, ?_⟩
  rw [pow_succ, ← mul_assoc]
  have := Nat.mul_le_mul hr (show m ≤ 2 ^ h * (100 + k) ^ c by omega)
  rw [mul_add, mul_comm _ 100, mul_comm _ k]
  omega

end Cheap
end OAI.LinearAlgebra.MatrixExponent.Coloring
end

/-! # Bitonic sorting in a prescribed order on encoded records -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Coloring

private theorem exchange {F : Type} [Field F] (t : ℕ) [L : LinearOrder (Val (word t))]
    {m : ℕ} (p : DNet F (.pair (word t) (word t)) .bit (fun x => decide (L.lt x.1 x.2)) m) :
    DNet F (.pair (word t) (word t)) (.pair (word t) (word t))
      (fun x => (min x.1 x.2, max x.1 x.2)) (m + 100 * (1 + t)) := by
  let a := word t
  have lo := selectWord F t
  have hi := lo.pre ((Rewire.swap a a).par (.id .bit))
  have k := ((DNet.id F (.pair a a)).pair p).comp (lo.pair hi)
  convert k.mono (n := m + 100 * (1 + t)) (by simp [wd, a]; omega) using 1
  funext ⟨x, y⟩
  by_cases hh : x < y
  · simp [hh, min_eq_left hh.le, max_eq_right hh.le]
  · simp [hh, min_eq_right (le_of_not_gt hh), max_eq_left (le_of_not_gt hh)]

variable {F : Type}
variable [Field F]
variable {A : Format}
variable [LinearOrder A.obj]
variable {m : ℕ}

theorem Circuit.sort (cmp : Circuit F (.pair A A) .bit (fun x => decide (x.1 < x.2)) m)
    (h : ℕ) :
    Circuit F (.vec h A) (.vec h A) (fun x => x ∘ Tuple.sort x)
      (2 ^ h * (h + 1) ^ 2 * (m + 100 * (1 + A.width) + A.width)) := by
  let t := A.width
  let a := word t
  let e : A.pins ≃ slots (word A.width) := Fintype.equivOfCardEq (by simp [Format.width])
  let decode (x : Val a) := A.code.symm (bits a x ∘ e)
  have inj : Function.Injective decode := by
    intro x y eq
    have hh := A.code.symm.injective eq
    apply (bits a).injective
    funext j
    simpa using congrFun hh (e.symm j)
  let ord : LinearOrder (Val a) := LinearOrder.lift' decode inj
  let _ := ord
  have hd : DNet F (.pair a a) .bit (fun x => decide (ord.lt x.1 x.2)) m :=
    cmp (.pair a a) .bit (e.sumCongr e) (.refl _)
  have hn := sortTree_net (exchange t hd) h
  rw [wd_word] at hn
  obtain ⟨L, hL⟩ := Layout.exists_tree a h
  let i := ((Equiv.refl (B h)).prodCongr e).trans L.positions
  apply Circuit.of_dnet (a := tree h a) (b := tree h a) i i hn
  intro x
  let read (y : Val (tree h a)) := decode ∘ L.read y
  have er (y : Val (tree h a)) :
      (Format.vec h A).code.symm (bits (tree h a) y ∘ i) = read y := by
    funext j
    change A.code.symm _ = A.code.symm _
    simp [Layout.read, i, Function.comp_def]
    rfl
  have ho : read (sortTree h x) = read x ∘ Tuple.sort (read x) := by
    apply List.ofFn_injective
    have ep (y : Val (tree h a)) : List.ofFn (read y) = (flatten h y).map decode := by
      rw [← hL y, List.map_ofFn]
    rw [ep]
    refine List.Perm.eq_of_pairwise' ?_ (Tuple.monotone_sort _).sortedLE_ofFn.pairwise ?_
    · exact List.pairwise_map.mpr (sortTree_sorted h x)
    · exact ((sortTree_perm h x).map decode).trans
        ((ep x).symm ▸ (Equiv.Perm.ofFn_comp_perm ..).symm)
  apply (Format.vec h A).code.symm.injective
  rw [Equiv.symm_apply_apply, er, er]
  exact ho

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

section
/-! # Comparing little-endian addresses -/

namespace OAI.LinearAlgebra.MatrixExponent.Coloring

private abbrev two := Wire.pair .bit .bit
private abbrev twoWords (n : ℕ) := Wire.pair (word n) (word n)

private def cmp (n : ℕ) (x : Val (twoWords n)) : Val two :=
  (decide (Lookup.value n x.1 < Lookup.value n x.2),
   decide (Lookup.value n x.1 = Lookup.value n x.2))

variable (F : Type)
variable [Field F]

private theorem cmp_net (n : ℕ) : DNet F (twoWords n) two (cmp n) (514 * n + 1) := by
  induction n with
  | zero => exact DNet.table F _ _ _ (by decide)
  | succ n ih =>
    let combine (x : Val (.pair two two)) : Val two :=
      (x.2.1 || (x.2.2 && !x.1.1 && x.1.2), x.2.2 && (x.1.1 == x.1.2))
    have gate : DNet F (.pair two two) two combine 512 := by
      obtain ⟨m, hm, hc⟩ := Net.dense (.pair two two) two
        (fun x y => if combine x = y then (1 : F) else 0)
      exact ⟨m, hc, hm⟩
    have f := (((DNet.id F two).par ih).pre (.middle .bit (word n) .bit (word n))).comp gate
    convert f.mono (n := 514 * (n + 1) + 1) (by simp [wd]; omega) using 1
    funext ⟨⟨i, x⟩, ⟨j, y⟩⟩
    cases i <;> cases j <;> apply Prod.ext <;> apply Bool.eq_iff_iff.mpr <;>
      simp [cmp, combine, Lookup.value] <;> omega

theorem lt_net (n : ℕ) : DNet F (twoWords n) .bit
    (fun x => decide (Lookup.value n x.1 < Lookup.value n x.2)) (520 * (1 + n)) :=
  ((cmp_net F n).comp (DNet.fst F .bit .bit)).mono (by simp [wd]; omega)

theorem code_addr (n : ℕ) (x : Val (word n)) :
    (Format.addr n).code (Control.index n x) = bits (word n) x := by
  change bits (word n) ((Control.index n).symm (Control.index n x)) = _
  rw [Equiv.symm_apply_apply]

theorem decode_addr (n : ℕ) (x : Val (word n)) :
    (Format.addr n).code.symm (bits (word n) x) = Control.index n x := by
  rw [← code_addr, Equiv.symm_apply_apply]

theorem decode_pair (n : ℕ) (x : Val (twoWords n)) :
    (Format.pair (.addr n) (.addr n)).code.symm (bits (twoWords n) x) =
      (Control.index n x.1, Control.index n x.2) :=
  Prod.ext (decode_addr n x.1) (decode_addr n x.2)

theorem numeric_lt (n : ℕ) :
    Circuit F (.pair (.addr n) (.addr n)) .bit (fun x => decide (x.1 < x.2)) (1000 * (1 + n)) := by
  apply Circuit.of_dnet (.refl _) (.refl _) ((lt_net F n).mono (n := 1000 * (1 + n)) (by omega))
  intro x
  exact congrArg (fun y : B n × B n => bits .bit (decide (y.1 < y.2))) (decode_pair n x).symm

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

section
/-! # Computing the ordered permutation of an array -/

namespace OAI.LinearAlgebra.MatrixExponent.Coloring

abbrev Format.lex (A D : Format) : Format :=
  ⟨Lex (A.obj × D.obj), A.pins ⊕ D.pins, (Format.pair A D).code⟩

@[simp] theorem Format.width_lex (A D : Format) :
    (A.lex D).width = A.width + D.width := Format.width_pair A D

variable {F : Type}
variable [Field F]

theorem small {A : Format} (hw : A.width ≤ 3) (f : A.obj → Bool) :
    Circuit F A .bit f 200 := by
  have hh : Install.Depends (Format.bit.code ∘ f ∘ A.code.symm) 3 := by
    intro i
    refine ⟨Finset.univ, hw, ?_⟩
    intro x y he
    rw [funext (fun j => he j (Finset.mem_univ _))]
  exact (hh.bnet F).mono (by change A.width + 134 * 1 ≤ 200; omega)

theorem lex_lt {A D : Format} [LinearOrder A.obj] [LinearOrder D.obj] {m n : ℕ}
    (ha : Circuit F (.pair A A) .bit (fun x => decide (x.1 < x.2)) m)
    (hd : Circuit F (.pair D D) .bit (fun x => decide (x.1 < x.2)) n) :
    Circuit F (.pair (.lex A D) (.lex A D)) .bit (fun x => decide (x.1 < x.2))
      (50 * (A.width + D.width) + 2 * m + n + 200) := by
  let X := Format.pair (.lex A D) (.lex A D)
  have l := Circuit.project (F := F) (A := X) (D := .pair A A)
    (f := fun x => (x.1.1, x.2.1)) (Sum.map Sum.inl Sum.inl)
    (by rintro x (i|j) <;> rfl)
  have r := Circuit.project (F := F) (A := X) (D := .pair A A)
    (f := fun x => (x.2.1, x.1.1)) (Sum.swap ∘ Sum.map Sum.inl Sum.inl)
    (by rintro x (i|j) <;> rfl)
  have u := Circuit.project (F := F) (A := X) (D := .pair D D)
    (f := fun x => (x.1.2, x.2.2)) (Sum.map Sum.inr Sum.inr)
    (by rintro x (i|j) <;> rfl)
  have g := small (F := F) (A := .pair .bit (.pair .bit .bit)) (by simp)
    (fun x => x.1 || (!x.2.1 && x.2.2))
  have net := ((l.comp ha).pair ((r.comp ha).pair (u.comp hd))).comp g
  convert net.mono (n := 50 * (A.width + D.width) + 2 * m + n + 200)
    (by simp only [X, Format.width_pair, Format.width_lex]; omega) using 1
  funext ⟨x, y⟩
  change decide (toLex (x.1, x.2) < toLex (y.1, y.2)) = _
  rw [Bool.eq_iff_iff]
  simp only [Function.comp_apply, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, Prod.Lex.toLex_lt_toLex]
  grind

private abbrev Fields (h k : ℕ) := Format.pair (.vec h (.addr k)) (.vec h .bit)
private abbrev Row (h k : ℕ) := Format.lex .bit (.lex (.addr k) (.addr h))

private def rows (h k : ℕ) (x : (Fields h k).obj) (i : B h) : (Row h k).obj :=
  toLex (!x.2 i, toLex (x.1 i, i))

private theorem prepared (F : Type) [Field F] (h k : ℕ) :
    Circuit F (Fields h k) (.vec h (Row h k)) (rows h k)
      ((Fields h k).width + 34 * (Format.vec h (Row h k)).width) := by
  classical
  have t : Install.Depends ((Format.vec h (Row h k)).code ∘ rows h k ∘ (Fields h k).code.symm) 1 := by
    rintro ⟨i, j | j | j⟩
    · refine ⟨{Sum.inr (i, ())}, by simp, fun x y e => ?_⟩
      exact congrArg Bool.not (e _ (by simp))
    · refine ⟨{Sum.inl (i, j)}, by simp, fun x y e => ?_⟩
      change (Format.addr k).code ((Format.addr k).code.symm _) _ =
        (Format.addr k).code ((Format.addr k).code.symm _) _
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact e _ (by simp)
    · exact ⟨∅, by simp, fun _ _ _ => rfl⟩
  exact t.bnet F

theorem cheap_permutation (F : Type) [Field F] (h k : ℕ) :
    Cheap F h (h + k) (.pair (.vec h (.addr k)) (.vec h .bit)) (Perm h)
      (fun x => ⇑(permutation x.1 x.2)) 40 := by
  have flag := small (F := F) (A := .pair .bit .bit) (by simp) (fun x => decide (x.1 < x.2))
  have cmp := lex_lt flag (lex_lt (numeric_lt F k) (numeric_lt F h))
  have hs := cmp.sort h
  have out := Circuit.project (F := F) (A := .vec h (Row h k)) (D := Perm h)
    (f := fun x i => (x i).2.2) (fun z => (z.1, .inr (.inr z.2))) (fun _ _ => rfl)
  have net := ((prepared F h k).comp hs).comp out
  refine (show Cheap F h (h + k) (Fields h k) (Perm h) _ 5 from ⟨_, net, ?_⟩).mono (by decide)
  simp only [Format.width_pair, Format.width_lex, Format.width_addr,
    Format.width_vec]
  rw [Format.width_bit]
  ring_nf
  omega

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

section
/-! # Simultaneous indirect reads of encoded data -/

namespace OAI.LinearAlgebra.MatrixExponent.Install.BNet

variable {F I J : Type}
variable [Field F]
variable [Fintype I]
variable [Fintype J]
variable {f : (I → Bool) → (J → Bool)}
variable {m : ℕ}

private theorem copiesFin (h : BNet F f m) (n : ℕ) :
    BNet F (fun (x : Fin n × I → Bool) (p : Fin n × J) =>
      f (fun j => x (p.1, j)) p.2) (n * m) := by
  induction n with
  | zero =>
    have hp := (BNet.id F (Fin 0 × I)).rename (.refl _) (Equiv.equivOfIsEmpty _ (Fin 0 × J))
    convert hp using 1
    · funext x p
      exact p.1.elim0
    · simp
  | succ n ih =>
    let e (M : Type) := (Equiv.sumProdDistrib (Fin n) (Fin 1) M).symm.trans
      (finSumFinEquiv.prodCongr (.refl M))
    have k := (h.rename (Equiv.uniqueProd I (Fin 1)).symm (Equiv.uniqueProd J (Fin 1)).symm)
    rw [Nat.succ_mul]
    convert (ih.parallel k).rename (e I) (e J) using 1
    funext x p
    obtain ⟨⟨i, j⟩ | ⟨i, j⟩, rfl⟩ := (e J).surjective p
    · simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rfl
    · rw [Fin.eq_zero i]
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rfl

theorem copies (h : BNet F f m) (P : Type) [Fintype P] :
    BNet F (fun (x : P × I → Bool) (p : P × J) => f (fun j => x (p.1, j)) p.2)
      (Fintype.card P * m) := by
  let e := (Fintype.equivFin P).symm
  convert (h.copiesFin _).rename (e.prodCongr (.refl I)) (e.prodCongr (.refl J)) using 1
  funext x p
  simp

end OAI.LinearAlgebra.MatrixExponent.Install.BNet

namespace OAI.LinearAlgebra.MatrixExponent.Coloring
open Install

private theorem read_all (F : Type) [Field F] (h : ℕ) (A : Format) :
    Circuit F (.pair (.vec h A) (Perm h)) (.vec h A) (fun y i => y.1 (y.2 i))
      ((2 ^ h * A.width + 2 ^ h * h) + 2 * (A.width * (2 ^ h + 2 ^ h * h)) +
        A.width * (10000 * 2 ^ h * (h + 1) ^ 3)) := by
  let e : A.pins × (B h ⊕ (B h × slots (word h))) →
      (Format.pair (.vec h A) (Perm h)).pins :=
    fun ⟨j, p⟩ => Sum.elim (fun i => .inl (i, j)) Sum.inr p
  have r := ((Control.read_net F h).copies A.pins).pull e
  have f := r.rename (.refl _) (Equiv.prodComm A.pins (B h))
  unfold Circuit
  convert f using 1
  · funext x ⟨i, j⟩
    change A.code (A.code.symm (fun j => x (.inl (Control.decode h (fun k => x (.inr (i, k))), j)))) j = _
    rw [Equiv.apply_symm_apply]
    rfl
  · simp [Format.width, Fintype.card_sum, Fintype.card_prod]

theorem Cheap.lookup (F : Type) [Field F] (h k : ℕ) (A : Format)
    (hh : h ≤ k) (ha : A.width ≤ k) :
    Cheap F h k (.pair (.vec h A) (Perm h)) (.vec h A) (fun y i => y.1 (y.2 i)) 8 := by
  refine ⟨_, read_all F h A, ?_⟩
  simp only [Format.width_pair, Format.width_vec, Format.width_addr]
  calc
    _ = 2 ^ h * (5 * A.width + 2 * h + 2 * A.width * h + A.width * (10000 * (h + 1) ^ 3)) := by ring
    _ ≤ 2 ^ h * (5 * k + 2 * k + 2 * k * k + k * (10000 * (k + 1) ^ 3)) := by gcongr
    _ ≤ 2 ^ h * (100 + k) ^ 8 := by gcongr; ring_nf; omega

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

/-!
# Simultaneous finite local tables with indirect addressing

The number of neighbors and the record format stay fixed as the
address width grows. The local truth table may depend on the center.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Coloring
open Install

variable {F : Type}
variable [Field F]
variable {A D : Format}
variable {h k c t : ℕ}

theorem Circuit.share (f : B t → A.obj → D.obj) {m : ℕ} (hf : ∀ i, Circuit F A D (f i) m) :
    Circuit F A (.vec t D) (fun x i => f i x) (2 ^ t * (3 * A.width + m)) :=
  BNet.share t _ hf

theorem Cheap.share (f : B t → A.obj → D.obj) (hf : ∀ i, Cheap F h k A D (f i) c)
    (ht : 2 ^ t ≤ k) : Cheap F h k A (.vec t D) (fun x i => f i x) (c + 2) := by
  let x := 2 ^ h * (100 + k) ^ c
  have hx (i) : Circuit F A D (f i) x := by
    obtain ⟨m, hm, he⟩ := hf i
    exact hm.mono (by unfold x; omega)
  obtain ⟨m, _, hm⟩ := hf 0
  have ha : A.width ≤ x := by unfold x; omega
  have hd : D.width ≤ x := by unfold x; omega
  refine ⟨_, Circuit.share f hx, ?_⟩
  rw [Format.width_vec, pow_add, ← mul_assoc]
  change A.width + 2 ^ t * D.width + 2 ^ t * (3 * A.width + x) ≤ x * (100 + k) ^ 2
  calc
    _ ≤ x + k * x + k * (3 * x + x) := by gcongr
    _ = x * (1 + 5 * k) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by nlinarith)

private theorem pick (F : Type) [Field F] (A : Format) (h k t : ℕ)
    (hh : h ≤ k) (ha : A.width ≤ k) (ht : 2 ^ t ≤ k) (j : B t) :
    Cheap F h k (.pair (.vec h A) (.vec t (Perm h))) (.pair (.vec h A) (Perm h))
      (fun x => (x.1, x.2 j)) 3 := by
  let X := Format.pair (.vec h A) (.vec t (Perm h))
  let Y := Format.pair (.vec h A) (Perm h)
  have bound : A.width + 2 ^ t * h ≤ (100 + k) ^ 2 := by
    nlinarith only [ha, Nat.mul_le_mul ht hh]
  have bx : X.width ≤ 2 ^ h * (100 + k) ^ 2 := by
    simp only [X, Format.width_pair, Format.width_vec, Format.width_addr]
    rw [mul_left_comm (2 ^ t), ← mul_add]
    exact Nat.mul_le_mul_left _ bound
  have by' : Y.width ≤ 2 ^ h * (100 + k) ^ 2 := by
    simp only [Y, Format.width_pair, Format.width_vec, Format.width_addr, ← mul_add]
    exact Nat.mul_le_mul_left _ (by nlinarith only [ha, hh])
  apply Cheap.project F bx by' (Sum.map _root_.id (fun i => (j, i)))
  rintro x (a | b) <;> rfl

/-- Gather a bounded number of neighbors from arbitrary address vectors. -/
theorem Cheap.neighbors (F : Type) [Field F] (A : Format) (h k t : ℕ)
    (hh : h ≤ k) (ha : A.width ≤ k) (ht : 2 ^ t ≤ k) :
    Cheap F h k (.pair (.vec h A) (.vec t (Perm h))) (.vec h (.vec t A))
      (fun x i j => x.1 (x.2 j i)) 12 := by
  let X := Format.pair (.vec h A) (.vec t (Perm h))
  have each (j : B t) : Cheap F h k X (.vec h A) (fun x i => x.1 (x.2 j i)) 9 :=
    (pick F A h k t hh ha ht j).comp (Cheap.lookup F h k A hh ha)
  have all := Cheap.share _ each ht
  let Z := Format.vec t (.vec h A)
  let W := Format.vec h (.vec t A)
  have bw : W.width ≤ 2 ^ h * (100 + k) ^ 2 := by
    simp only [W, Format.width_vec]
    exact Nat.mul_le_mul_left _ (by nlinarith only [Nat.mul_le_mul ht ha])
  have bz : Z.width ≤ 2 ^ h * (100 + k) ^ 2 := by
    simpa only [Z, W, Format.width_vec, mul_left_comm] using bw
  have flip : Cheap F h k Z W (fun x i j => x j i) 3 :=
    Cheap.project F bz bw (fun p => (p.2.1, p.1, p.2.2)) fun _ _ => rfl
  have ans := all.comp flip
  simp only [Function.comp_def] at ans
  exact ans

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

section
/-!
# Evaluating address coincidences

Transpose the address lists and compare every pair at the same center.
Only the fixed-size matrix of equality bits enters the arbitrary table.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Coloring

theorem numeric_eq (F : Type) [Field F] (h : ℕ) :
    Circuit F (.pair (.addr h) (.addr h)) .bit (fun x => decide (x.1 = x.2)) (2 * h + 1) := by
  apply Circuit.of_dnet (.refl _) (.refl _) (Lookup.eq_net F h)
  intro x
  simp only [Equiv.coe_refl, Function.comp_id, decode_pair h x, (Control.index h).injective.eq_iff]

end OAI.LinearAlgebra.MatrixExponent.Coloring
end
