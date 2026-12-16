module

public import SortVsCheck.Relative
public import SortVsCheck.Monotone
public import SortVsCheck.AstraPairPrefix

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

/-- The earlier and later key in a block of two keys. -/
def uniformPairKey {k : ℕ} (r : Fin k) (side : Bool) : Fin (2*k) :=
  ⟨2*r.val + side.toNat, by
    have hr := r.isLt
    cases side
    · simp
    · change 2*r.val+1 < 2*k
      omega⟩

/-- The low bits after a prefix of width h. -/
def uniformSuffix {n h s : ℕ} (x : Fin (n*(h+s)) → Bool) (i : Fin n) : Fin s → Bool :=
  fun j => x (pos i (Fin.natAdd h j))

/-- Two adjacent keys share each h-bit prefix, in ascending prefix order. -/
def uniformAssign {h s : ℕ} (x : Fin ((2*2^h)*(h+s)) → Bool) :
    Fin ((2*2^h)*(h+s)) → Bool :=
  ofKeys fun i => Fin.append (binTag h (i.val/2)) (uniformSuffix x i)

theorem uniformAssign_val {h s : ℕ} (x : Fin ((2*2^h)*(h+s)) → Bool)
    (i : Fin (2*2^h)) :
    val (key (uniformAssign x) i) = (i.val/2)*2^s + val (uniformSuffix x i) := by
  have hi : i.val/2 < 2^h := by have := i.isLt; omega
  rw [uniformAssign, key_ofKeys, val_append, val_binTag, Nat.mod_eq_of_lt hi]

/-- A fixed increasing prefix for each pair leaves only the within-pair
suffix comparisons. The hypothesis states the numeric prefix/suffix split. -/
theorem sortedKeys_iff_uniformPair_suffix {k h s : ℕ} {x : Fin ((2*k)*(h+s)) → Bool}
    (tail : Fin (2*k) → Fin s → Bool)
    (hv : ∀ i, val (key x i) = (i.val/2)*2^s + val (tail i)) :
    SortedKeys x ↔
      ∀ r : Fin k, val (tail (uniformPairKey r false)) ≤ val (tail (uniformPairKey r true)) := by
  constructor
  · intro hs r
    have hl := hs (uniformPairKey r false) (uniformPairKey r true)
      (show 2*r.val + false.toNat ≤ 2*r.val + true.toNat by simp)
    rw [hv,hv] at hl
    have hf : (uniformPairKey r false).val / 2 = r.val := by
      change (2*r.val + false.toNat)/2 = r.val
      simp
    have ht : (uniformPairKey r true).val / 2 = r.val := by
      change (2*r.val + true.toNat)/2 = r.val
      simp
      omega
    rw [hf,ht] at hl
    omega
  · intro hs i j hij
    rw [hv,hv]
    have hij' : i.val ≤ j.val := hij
    by_cases hsame : i.val/2 = j.val/2
    · by_cases heq : i = j
      · subst j; exact le_rfl
      · have hlt : i.val < j.val := by
          have hn : i.val ≠ j.val := fun hh => heq (Fin.ext hh)
          omega
        let r : Fin k := ⟨i.val/2, by have := i.isLt; omega⟩
        have ha : i = uniformPairKey r false := Fin.ext (by
          change i.val = 2*(i.val/2) + false.toNat
          simp
          omega)
        have hb : j = uniformPairKey r true := Fin.ext (by
          change j.val = 2*(i.val/2) + true.toNat
          simp
          omega)
        have hr := hs r
        rw [← ha, ← hb] at hr
        rw [hsame]
        exact Nat.add_le_add_left hr _
    · have hd : i.val/2 + 1 ≤ j.val/2 := by omega
      have hmul := Nat.mul_le_mul_right (2^s) hd
      rw [Nat.add_mul, one_mul] at hmul
      have ht := val_lt (tail i)
      omega

/-- Uniform prefix replacement reduces checking to one suffix comparison per pair. -/
theorem sortedKeys_uniformAssign_iff {h s : ℕ} (x : Fin ((2*2^h)*(h+s)) → Bool) :
    SortedKeys (uniformAssign x) ↔
      ∀ r : Fin (2^h), val (uniformSuffix x (uniformPairKey r false)) ≤
        val (uniformSuffix x (uniformPairKey r true)) :=
  sortedKeys_iff_uniformPair_suffix (uniformSuffix x) (uniformAssign_val x)

private theorem uniform_val_mono : ∀ {w : ℕ} {a b : Fin w → Bool},
    (∀ j, (a j).toNat ≤ (b j).toNat) → val a ≤ val b
  | 0, _, _, _ => le_rfl
  | w+1, a, b, h => by
    have ih := uniform_val_mono (a := fun j : Fin w => a j.castSucc)
      (b := fun j : Fin w => b j.castSucc) (fun j => h j.castSucc)
    have hl := h (Fin.last w)
    simp only [val]
    omega

private theorem uniform_val_flip_lt {h : ℕ} (a : Fin h → Bool) (j : Fin h)
    (z : a j = false) : val a < val (upd j true a) := by
  apply lt_of_le_of_ne
  · apply uniform_val_mono
    intro l
    by_cases he : l = j
    · subst l; simp [z]
    · simp [upd_ne he]
  · intro he
    have h := congrFun (val_injective he) j
    rw [z, upd_same] at h
    contradiction

private theorem uniform_val_flip_gt {h : ℕ} (a : Fin h → Bool) (j : Fin h)
    (z : a j = true) : val (upd j false a) < val a := by
  have h := uniform_val_flip_lt (upd j false a) j (upd_same _ _ _)
  have he : upd j true (upd j false a) = upd j true a := Function.update_idem _ _ _
  rw [he, upd_eq_self z] at h
  exact h

/-- Assigning the uniform prefixes leaves the suffix wires untouched. -/
@[simp] theorem uniformSuffix_assign {h s : ℕ} (x : Fin ((2*2^h)*(h+s)) → Bool)
    (i : Fin (2*2^h)) : uniformSuffix (uniformAssign x) i = uniformSuffix x i := by
  funext j
  simp [uniformSuffix, uniformAssign, Fin.append_right]

/-- Every uniform prefix bit has a compatible sorted row whose single flip
breaks sortedness. Positive suffix width provides the strict comparison across
a pair boundary when a changed prefix ties the neighboring prefix. -/
theorem uniform_prefix_rejecting_flip {h s : ℕ} (hs : 1 ≤ s)
    (i : Fin (2*2^h)) (l : Fin h) :
    ∃ z : Fin ((2*2^h)*(h+s)) → Bool, uniformAssign z = z ∧ SortedKeys z ∧
      ¬SortedKeys (upd (pos i (Fin.castAdd s l)) (!(z (pos i (Fin.castAdd s l)))) z) := by
  let p := binTag h (i.val/2)
  let b := p l
  let raw : Fin ((2*2^h)*(h+s)) → Bool := ofKeys fun (k : Fin (2*2^h)) =>
    Fin.append (fun _ : Fin h => false)
      (fun _ : Fin s => if k.val/2 = i.val/2 then !b else b)
  let z := uniformAssign raw
  let r := upd l (!b) p
  let x := upd (pos i (Fin.castAdd s l)) (!b) z
  have hraw (k : Fin (2*2^h)) : uniformSuffix raw k =
      fun _ => if k.val/2 = i.val/2 then !b else b := by
    funext j
    simp [raw,uniformSuffix,Fin.append_right]
  have hz (k : Fin (2*2^h)) : val (key z k) =
      (k.val/2)*2^s + val (fun _ : Fin s => if k.val/2 = i.val/2 then !b else b) := by
    rw [uniformAssign_val,hraw]
  have hbit : z (pos i (Fin.castAdd s l)) = b := by simp [z,uniformAssign,b,p,Fin.append_left]
  have hq : val p = i.val/2 := by
    have hi : i.val/2 < 2^h := by have := i.isLt; omega
    simp [p,val_binTag,Nat.mod_eq_of_lt hi]
  have hv : val (key x i) = val r * 2^s + val (fun _ : Fin s => !b) := by
    have he : key x i = Fin.append r (uniformSuffix raw i) := by
      funext j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · rw [Fin.append_left]
        by_cases hj : j = l
        · subst j
          simp [x,r,key]
        · have hn : pos i (Fin.castAdd s j) ≠ pos i (Fin.castAdd s l) :=
            fun e => hj (Fin.ext (congrArg (fun p : Fin (h+s) => p.val) (pos_injective e).2))
          simp [x,r,key,upd_ne hn,upd_ne hj,z,uniformAssign,p,Fin.append_left]
      · have hn : pos i (Fin.natAdd h j) ≠ pos i (Fin.castAdd s l) := by
          intro e
          have he := congrArg Fin.val (pos_injective e).2
          have := l.isLt
          simp at he
          omega
        simp [x,key,upd_ne hn,z,uniformAssign,Fin.append_right,uniformSuffix]
    rw [he,val_append,hraw]
    simp
  have others (k : Fin (2*2^h)) (hk : k ≠ i) : key x k = key z k := by
    funext j
    exact upd_ne (fun e => hk (pos_injective e).1) _ _
  refine ⟨z, ?_, ?_, ?_⟩
  · change uniformAssign (uniformAssign raw) = uniformAssign raw
    conv_lhs => rw [uniformAssign]
    rw [show (fun i : Fin (2*2^h) => Fin.append (binTag h (i.val/2))
      (uniformSuffix (uniformAssign raw) i)) =
      (fun i => Fin.append (binTag h (i.val/2)) (uniformSuffix raw i)) from by
        funext i; rw [uniformSuffix_assign]]
    rfl
  · apply (sortedKeys_uniformAssign_iff raw).2
    intro k
    rw [hraw,hraw]
    have hf : (uniformPairKey k false).val/2 = k.val := by
      change (2*k.val+0)/2 = k.val
      omega
    have ht : (uniformPairKey k true).val/2 = k.val := by
      change (2*k.val+1)/2 = k.val
      omega
    rw [hf,ht]
  · rw [hbit]
    change ¬SortedKeys x
    intro hsort
    have hmax := val_const_true s
    have hpow : 2 ≤ 2^s := by
      obtain ⟨t,rfl⟩ : ∃ t, s = t+1 := ⟨s-1,by omega⟩
      rw [pow_succ]
      have : 0 < 2^t := by positivity
      omega
    cases hb : b
    · have hlt : val p < val r := by
        have hp : p l = false := hb
        simpa [r,hb] using uniform_val_flip_lt p l hp
      have hlt' := val_lt r
      have hi : i.val+1 < 2*2^h := by have := i.isLt; omega
      let j : Fin (2*2^h) := ⟨i.val+1,hi⟩
      have hj : j ≠ i := by intro e; have := congrArg Fin.val e; change i.val+1 = i.val at this; omega
      have hl := hsort i j (show i.val ≤ i.val+1 by omega)
      rw [hv,others j hj,hz] at hl
      have hdiv : j.val/2 ≤ i.val/2+1 := by change (i.val+1)/2 ≤ _; omega
      by_cases hd : j.val/2 = i.val/2
      · simp [hd] at hl
        have hm := Nat.mul_le_mul_right (2^s) (show val p + 1 ≤ val r by omega)
        rw [Nat.add_mul,one_mul,hq] at hm
        omega
      · have hm := Nat.mul_le_mul_right (2^s) (show j.val/2 ≤ val r by omega)
        simp [hd,hb,val_const_false] at hl
        omega
    · have hlt : val r < val p := by
        have hp : p l = true := hb
        simpa [r,hb] using uniform_val_flip_gt p l hp
      have hi : 0 < i.val := by omega
      let j : Fin (2*2^h) := ⟨i.val-1,by have := i.isLt; omega⟩
      have hj : j ≠ i := by intro e; have := congrArg Fin.val e; change i.val-1 = i.val at this; omega
      have hl := hsort j i (show i.val-1 ≤ i.val by omega)
      rw [others j hj,hz,hv] at hl
      have hdiv : i.val/2 ≤ j.val/2+1 := by change _ ≤ (i.val-1)/2+1; omega
      by_cases hd : j.val/2 = i.val/2
      · simp [hd] at hl
        have hm := Nat.mul_le_mul_right (2^s) (show val r + 1 ≤ val p by omega)
        rw [Nat.add_mul,one_mul,hq] at hm
        omega
      · have hm := Nat.mul_le_mul_right (2^s) (show val r ≤ j.val/2 by omega)
        simp [hd,hb,val_const_false] at hl
        omega

/-- The uniform pair-prefix restriction gives the fixed-bit loss plus the
weight of the conjunction of independent suffix comparisons. -/
theorem checksSorted_uniform_size_ge {h s : ℕ} (hs : 1 ≤ s)
    {C : Circuit (fullSignature 2 Bool) ((2*2^h)*(h+s)) 1}
    (hC : ChecksSorted B2 C) :
    (2*2^h)*h + 2^h*(3*s-2) + (2^h-1) ≤ C.size := by
  obtain ⟨v,rfl⟩ : ∃ v, s = v+1 := ⟨s-1,by omega⟩
  let pref := fun p : Fin (2*2^h) × Fin h => pos p.1 (Fin.castAdd (v+1) p.2)
  let T := Finset.univ.image pref
  let d := uniformAssign (fun _ : Fin ((2*2^h)*(h+(v+1))) => false)
  have cp : Function.Injective pref := by
    intro x y e
    obtain ⟨h₁,h₂⟩ := pos_injective e
    exact Prod.ext h₁ (Fin.ext (congrArg (fun i : Fin (h+(v+1)) => i.val) h₂))
  have hcard : T.card = (2*2^h)*h := by
    dsimp [T]
    rw [Finset.card_image_of_injective _ cp,Finset.card_univ,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_fin]
  have hmem (i : Fin (2*2^h)) (j : Fin h) : pos i (Fin.castAdd (v+1) j) ∈ T :=
    Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩
  have hnot (i : Fin (2*2^h)) (j : Fin (v+1)) : pos i (Fin.natAdd h j) ∉ T := by
    intro hm
    obtain ⟨⟨i',j'⟩,_,he⟩ := Finset.mem_image.mp hm
    have eq := congrArg Fin.val (pos_injective he).2
    change j'.val = h+j.val at eq
    have := j'.isLt
    omega
  have hpre (z : Fin ((2*2^h)*(h+(v+1))) → Bool)
      (i : Fin (2*2^h)) (j : Fin h) :
      uniformAssign z (pos i (Fin.castAdd (v+1) j)) = d (pos i (Fin.castAdd (v+1) j)) := by
    simp [uniformAssign,d,Fin.append_left]
  have he (z : Fin ((2*2^h)*(h+(v+1))) → Bool) : assignOn T d z = uniformAssign z := by
    funext p
    obtain ⟨i,j,rfl⟩ := pos_surjective p
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simpa [assignOn,hmem] using (hpre z i l).symm
    · simp [assignOn,hnot,uniformAssign,uniformSuffix,Fin.append_right]
  let coord := fun (r : Fin (2^h)) (p : Bool × Fin (v+1)) =>
    pos (uniformPairKey r p.1) (Fin.natAdd h p.2)
  have pair_inj {r q : Fin (2^h)} {a b : Bool}
      (e : uniformPairKey r a = uniformPairKey q b) : r = q ∧ a = b := by
    have hv := congrArg Fin.val e
    change 2*r.val+a.toNat = 2*q.val+b.toNat at hv
    cases a <;> cases b <;> simp at hv ⊢
    · exact Fin.ext hv
    · omega
    · omega
    · exact Fin.ext hv
  have hinj (i : Fin (2^h)) (_ : i ∈ Finset.univ) : Function.Injective (coord i) := by
    intro p q eq
    obtain ⟨ha,hb⟩ := pos_injective eq
    exact Prod.ext (pair_inj ha).2
      (Fin.ext (by have hv := congrArg (fun i : Fin (h+(v+1)) => i.val) hb; simp at hv; exact hv))
  have hdisj (i : Fin (2^h)) (_ : i ∈ Finset.univ) (j : Fin (2^h))
      (_ : j ∈ Finset.univ) (hij : i ≠ j) (p q) : coord i p ≠ coord j q :=
    fun eq => hij (pair_inj (pos_injective eq).1).1
  have hJ : (Finset.univ : Finset (Fin (2^h))).Nonempty :=
    ⟨⟨0,by positivity⟩,Finset.mem_univ _⟩
  have hlo := checksSorted_size_ge_assigned_pairs hC T d (by
    intro t ht
    obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨z,hz,hacc,hrej⟩ := uniform_prefix_rejecting_flip (s := v+1) (by omega) i j
    have hcompat (p : Fin ((2*2^h)*(h+(v+1)))) (hp : p ∈ T) : z p = d p := by
      obtain ⟨⟨a,b⟩,_,rfl⟩ := Finset.mem_image.mp hp
      change z (pos a (Fin.castAdd (v+1) b)) = _
      rw [← congrFun hz (pos a (Fin.castAdd (v+1) b))]
      exact hpre z a b
    refine ⟨z,hcompat,hacc,?_⟩
    change ¬SortedKeys (upd (pos i (Fin.castAdd (v+1) j))
      (!(d (pos i (Fin.castAdd (v+1) j)))) z)
    rw [← hcompat _ (hmem i j)]
    exact hrej) hJ (fun _ => v) coord hinj hdisj (by
      intro z
      rw [he,sortedKeys_uniformAssign_iff]
      simp [coord,LEG]
      rfl)
  simpa [hcard,Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hlo

end SortVsCheck
