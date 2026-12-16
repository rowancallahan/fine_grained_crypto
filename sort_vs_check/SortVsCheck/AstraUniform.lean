module

public import SortVsCheck.Relative
public import SortVsCheck.Monotone
public import SortVsCheck.AstraPartial
public import SortVsCheck.AstraCheckN

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits BlockZero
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
def partialPairAssign {k h s : ℕ} (x : Fin ((2*k)*(h+s)) → Bool) :
    Fin ((2*k)*(h+s)) → Bool :=
  ofKeys fun i => Fin.append (binTag h (i.val/2)) (uniformSuffix x i)

theorem partialPairAssign_val {k h s : ℕ} (hk : k ≤ 2^h) (x : Fin ((2*k)*(h+s)) → Bool)
    (i : Fin (2*k)) :
    val (key (partialPairAssign x) i) = (i.val/2)*2^s + val (uniformSuffix x i) := by
  have hi : i.val/2 < 2^h := by have := i.isLt; omega
  rw [partialPairAssign, key_ofKeys, val_append, val_binTag, Nat.mod_eq_of_lt hi]

/-- Two adjacent keys share each h-bit prefix, in ascending prefix order. -/
def uniformAssign {h s : ℕ} (x : Fin ((2*2^h)*(h+s)) → Bool) :
    Fin ((2*2^h)*(h+s)) → Bool :=
  partialPairAssign x

theorem uniformAssign_val {h s : ℕ} (x : Fin ((2*2^h)*(h+s)) → Bool)
    (i : Fin (2*2^h)) :
    val (key (uniformAssign x) i) = (i.val/2)*2^s + val (uniformSuffix x i) := by
  exact partialPairAssign_val le_rfl x i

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

/-- Consecutive pair tags leave one suffix comparison per pair. -/
theorem sortedKeys_partialPairAssign_iff {k h s : ℕ} (hk : k ≤ 2^h)
    (x : Fin ((2*k)*(h+s)) → Bool) :
    SortedKeys (partialPairAssign x) ↔
      ∀ r : Fin k, val (uniformSuffix x (uniformPairKey r false)) ≤
        val (uniformSuffix x (uniformPairKey r true)) :=
  sortedKeys_iff_uniformPair_suffix (uniformSuffix x) (partialPairAssign_val hk x)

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
@[simp] theorem uniformSuffix_partialPairAssign {k h s : ℕ} (x : Fin ((2*k)*(h+s)) → Bool)
    (i : Fin (2*k)) : uniformSuffix (partialPairAssign x) i = uniformSuffix x i := by
  funext j
  simp [uniformSuffix, partialPairAssign, Fin.append_right]

/-- Every prefix bit with a successor, and every set prefix bit, has a compatible sorted row whose single flip
breaks sortedness. Positive suffix width provides the strict comparison across
a pair boundary when a changed prefix ties the neighboring prefix. -/
theorem partialPair_prefix_rejecting_flip {k h s : ℕ} (hk : k ≤ 2^h) (hs : 1 ≤ s)
    (i : Fin (2*k)) (l : Fin h)
    (hend : i.val+1 < 2*k ∨ binTag h (i.val/2) l = true) :
    ∃ z : Fin ((2*k)*(h+s)) → Bool, partialPairAssign z = z ∧ SortedKeys z ∧
      ¬SortedKeys (upd (pos i (Fin.castAdd s l)) (!(z (pos i (Fin.castAdd s l)))) z) := by
  let p := binTag h (i.val/2)
  let b := p l
  let raw : Fin ((2*k)*(h+s)) → Bool := ofKeys fun (q : Fin (2*k)) =>
    Fin.append (fun _ : Fin h => false)
      (fun _ : Fin s => if q.val/2 = i.val/2 then !b else b)
  let z := partialPairAssign raw
  let r := upd l (!b) p
  let x := upd (pos i (Fin.castAdd s l)) (!b) z
  have hraw (q : Fin (2*k)) : uniformSuffix raw q =
      fun _ => if q.val/2 = i.val/2 then !b else b := by
    funext j
    simp [raw,uniformSuffix,Fin.append_right]
  have hz (q : Fin (2*k)) : val (key z q) =
      (q.val/2)*2^s + val (fun _ : Fin s => if q.val/2 = i.val/2 then !b else b) := by
    rw [partialPairAssign_val hk,hraw]
  have hbit : z (pos i (Fin.castAdd s l)) = b := by simp [z,partialPairAssign,b,p,Fin.append_left]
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
          simp [x,r,key,upd_ne hn,upd_ne hj,z,partialPairAssign,p,Fin.append_left]
      · have hn : pos i (Fin.natAdd h j) ≠ pos i (Fin.castAdd s l) := by
          intro e
          have he := congrArg Fin.val (pos_injective e).2
          have := l.isLt
          simp at he
          omega
        simp [x,key,upd_ne hn,z,partialPairAssign,Fin.append_right,uniformSuffix]
    rw [he,val_append,hraw]
    simp
  have others (q : Fin (2*k)) (hne : q ≠ i) : key x q = key z q := by
    funext j
    exact upd_ne (fun e => hne (pos_injective e).1) _ _
  refine ⟨z, ?_, ?_, ?_⟩
  · change partialPairAssign (partialPairAssign raw) = partialPairAssign raw
    conv_lhs => rw [partialPairAssign]
    rw [show (fun i : Fin (2*k) => Fin.append (binTag h (i.val/2))
      (uniformSuffix (partialPairAssign raw) i)) =
      (fun i => Fin.append (binTag h (i.val/2)) (uniformSuffix raw i)) from by
        funext i; rw [uniformSuffix_partialPairAssign]]
    rfl
  · apply (sortedKeys_partialPairAssign_iff hk raw).2
    intro q
    rw [hraw,hraw]
    have hf : (uniformPairKey q false).val/2 = q.val := by
      change (2*q.val+0)/2 = q.val
      omega
    have ht : (uniformPairKey q true).val/2 = q.val := by
      change (2*q.val+1)/2 = q.val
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
      have hi : i.val+1 < 2*k := hend.resolve_right (by simpa [b,p] using hb)
      let j : Fin (2*k) := ⟨i.val+1,hi⟩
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
      let j : Fin (2*k) := ⟨i.val-1,by have := i.isLt; omega⟩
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

@[simp] theorem uniformSuffix_assign {h s : ℕ} (x : Fin ((2*2^h)*(h+s)) → Bool)
    (i : Fin (2*2^h)) : uniformSuffix (uniformAssign x) i = uniformSuffix x i := by
  funext j
  exact congrFun (uniformSuffix_partialPairAssign x i) j

/-- Every uniform prefix bit has a compatible sorted row whose single flip
breaks sortedness. Positive suffix width provides the strict comparison across
a pair boundary when a changed prefix ties the neighboring prefix. -/
theorem uniform_prefix_rejecting_flip {h s : ℕ} (hs : 1 ≤ s)
    (i : Fin (2*2^h)) (l : Fin h) :
    ∃ z : Fin ((2*2^h)*(h+s)) → Bool, uniformAssign z = z ∧ SortedKeys z ∧
      ¬SortedKeys (upd (pos i (Fin.castAdd s l)) (!(z (pos i (Fin.castAdd s l)))) z) := by
  apply partialPair_prefix_rejecting_flip le_rfl hs i l
  by_cases hi : i.val+1 < 2*2^h
  · exact Or.inl hi
  right
  cases hb : binTag h (i.val/2) l
  · have hlt := uniform_val_flip_lt _ _ hb
    have hmax := val_lt (upd l true (binTag h (i.val/2)))
    have hh : i.val/2 < 2^h := by have := i.isLt; omega
    rw [val_binTag,Nat.mod_eq_of_lt hh] at hlt
    have := i.isLt
    omega
  · rfl

/-- Consecutive pair prefixes in the straight-line family model. -/
theorem checkPartialPair_family_lower {k h s : ℕ} (hk0 : 1 ≤ k) (hk : k ≤ 2^h) (hs : 1 ≤ s)
    {S : Finset (BF ((2*k)*(h+s)))} {F : BF ((2*k)*(h+s))}
    (hS : SL S) (hW : IsWire S F) (hF : ∀ z, F z = true ↔ SortedKeys z) :
    (2*k)*h + k*(3*s-2) + (k-1) ≤ N S := by
  obtain ⟨v,rfl⟩ : ∃ v, s = v+1 := ⟨s-1,by omega⟩
  let pref := fun p : Fin (2*k) × Fin h => pos p.1 (Fin.castAdd (v+1) p.2)
  let L : Fin (2*k) := ⟨2*k-1,by omega⟩
  let U := Finset.univ.image (fun j : Fin h => pos L (Fin.castAdd (v+1) j))
  let T := Finset.univ.image pref
  let d := partialPairAssign (fun _ : Fin ((2*k)*(h+(v+1))) => false)
  have cp : Function.Injective pref := by
    intro x y e
    obtain ⟨h₁,h₂⟩ := pos_injective e
    exact Prod.ext h₁ (Fin.ext (congrArg (fun i : Fin (h+(v+1)) => i.val) h₂))
  have hcard : T.card = (2*k)*h := by
    dsimp [T]
    rw [Finset.card_image_of_injective _ cp,Finset.card_univ,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_fin]
  have hmem (i : Fin (2*k)) (j : Fin h) : pos i (Fin.castAdd (v+1) j) ∈ T :=
    Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩
  have hnot (i : Fin (2*k)) (j : Fin (v+1)) : pos i (Fin.natAdd h j) ∉ T := by
    intro hm
    obtain ⟨⟨i',j'⟩,_,he⟩ := Finset.mem_image.mp hm
    have eq := congrArg Fin.val (pos_injective he).2
    change j'.val = h+j.val at eq
    have := j'.isLt
    omega
  have hpre (z : Fin ((2*k)*(h+(v+1))) → Bool)
      (i : Fin (2*k)) (j : Fin h) :
      partialPairAssign z (pos i (Fin.castAdd (v+1) j)) = d (pos i (Fin.castAdd (v+1) j)) := by
    simp [partialPairAssign,d,Fin.append_left]
  have he (z : Fin ((2*k)*(h+(v+1))) → Bool) : assignOn T d z = partialPairAssign z := by
    funext p
    obtain ⟨i,j,rfl⟩ := pos_surjective p
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simpa [assignOn,hmem] using (hpre z i l).symm
    · simp [assignOn,hnot,partialPairAssign,uniformSuffix,Fin.append_right]
  let coord := fun (r : Fin k) (p : Bool × Fin (v+1)) =>
    pos (uniformPairKey r p.1) (Fin.natAdd h p.2)
  have pair_inj {r q : Fin k} {a b : Bool}
      (e : uniformPairKey r a = uniformPairKey q b) : r = q ∧ a = b := by
    have hv := congrArg Fin.val e
    change 2*r.val+a.toNat = 2*q.val+b.toNat at hv
    cases a <;> cases b <;> simp at hv ⊢
    · exact Fin.ext hv
    · omega
    · omega
    · exact Fin.ext hv
  have hinj (i : Fin k) (_ : i ∈ Finset.univ) : Function.Injective (coord i) := by
    intro p q eq
    obtain ⟨ha,hb⟩ := pos_injective eq
    exact Prod.ext (pair_inj ha).2
      (Fin.ext (by have hv := congrArg (fun i : Fin (h+(v+1)) => i.val) hb; simp at hv; exact hv))
  have hdisj (i : Fin k) (_ : i ∈ Finset.univ) (j : Fin k)
      (_ : j ∈ Finset.univ) (hij : i ≠ j) (p q) : coord i p ≠ coord j q :=
    fun eq => hij (pair_inj (pos_injective eq).1).1
  have hJ : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0,by positivity⟩,Finset.mem_univ _⟩
  let V := T \ U
  have hU : U ⊆ T := by
    intro q hq
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
    exact hmem L j
  have hcU : U.card = h := by
    dsimp [U]
    rw [Finset.card_image_of_injective _ ?_,Finset.card_univ,Fintype.card_fin]
    intro a b hab
    exact Fin.ext (congrArg (fun j : Fin (h+(v+1)) => j.val) (pos_injective hab).2)
  have split : V.card + h = T.card := by
    calc V.card + h = V.card + U.card := congrArg (V.card + ·) hcU.symm
         _ = T.card := Finset.card_sdiff_add_card_eq_card hU
  have hcomp (z : Fin ((2*k)*(h+(v+1))) → Bool) :
      assignOn U d (assignOn V d z) = assignOn T d z := by
    funext q
    by_cases hu : q ∈ U
    · simp [assignOn,hu,hU hu]
    · simp [assignOn,hu,V]
  let dL : Fin ((2*k)*(h+(v+1))) → Bool := ofKeys fun i =>
    if i = L then Fin.append (binTag h (L.val/2)) (fun _ => false) else fun _ => false
  have hsame : assignOn U dL = assignOn U d := by
    funext z q
    by_cases hu : q ∈ U
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
      simp [assignOn,hu,dL,d,partialPairAssign,Fin.append_left]
    · simp [assignOn,hu]
  have hl := lastPrefix_loss_at (by omega : 2 ≤ 2*k) (by omega : 0 < v+1)
    L rfl (binTag h (L.val/2)) hS hW hF
  change N (S.image (precomp (assignOn U dL))) + h ≤ N S at hl
  rw [hsame] at hl
  let R := S.image (precomp (assignOn U d))
  let g := precomp (assignOn U d) F
  have hR : SL R := sl_cmp _ (assignOn_atom U d) hS
  have hg : IsWire R g := isWire_cmp _ (assignOn_atom U d) hW
  have hlo := wire_size_ge_assigned_pairs hR hg V d (by
    intro t ht
    obtain ⟨htT,htU⟩ := Finset.mem_sdiff.mp ht
    obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp htT
    have hi : i.val+1 < 2*k := by
      by_contra hn
      have hi := i.isLt
      have ei : i = L := Fin.ext (by dsimp [L]; omega)
      subst i
      exact htU (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    obtain ⟨z,hz,hacc,hrej⟩ := partialPair_prefix_rejecting_flip hk (s := v+1)
      (by omega) i j (Or.inl hi)
    have hagree (q : _) (hq : q ∈ T) : z q = d q := by
      obtain ⟨⟨a,b⟩,_,rfl⟩ := Finset.mem_image.mp hq
      change z (pos a (Fin.castAdd (v+1) b)) = _
      rw [← congrFun hz (pos a (Fin.castAdd (v+1) b))]
      exact hpre z a b
    let t := pos i (Fin.castAdd (v+1) j)
    have hfix (y : Fin ((2*k)*(h+(v+1))) → Bool) (hy : ∀ q ∈ U, y q = d q) :
        assignOn U d y = y := by
      funext q
      by_cases hq : q ∈ U
      · simp [assignOn,hq,hy q hq]
      · simp [assignOn,hq]
    have hz' := hfix z (fun q hq => hagree q (hU hq))
    have hf' := hfix (upd t (!(d t)) z) (by
      intro q hq
      have he : q ≠ t := fun e => htU (show t ∈ U from e ▸ hq)
      rw [upd_ne he]
      exact hagree q (hU hq))
    refine ⟨z,fun q hq => hagree q (Finset.mem_sdiff.mp hq).1,?_,?_⟩
    · exact (hF _).mpr (hz'.symm ▸ hacc)
    · apply Bool.eq_false_iff.mpr
      intro hc
      change F (assignOn U d (upd t (!(d t)) z)) = true at hc
      rw [hf'] at hc
      apply hrej
      have hh := (hF _).mp hc
      change SortedKeys (upd t (!(z t)) z)
      rw [hagree t (hmem i j)]
      exact hh) hJ (fun _ => v) coord hinj hdisj (by
      intro z
      change F (assignOn U d (assignOn V d z)) = true ↔ _
      rw [hcomp,hF,he,sortedKeys_partialPairAssign_iff hk]
      simp [coord,LEG]
      rfl)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hlo
  change V.card + k*(3*(v+1)-2) + (k-1) ≤ N R at hlo
  change N R + h ≤ N S at hl
  rw [hcard] at split
  omega

/-- The uniform restriction in the straight-line family model. -/
theorem checkUniform_family_lower {h s : ℕ} (hs : 1 ≤ s)
    {S : Finset (BF ((2*2^h)*(h+s)))} {F : BF ((2*2^h)*(h+s))}
    (hS : SL S) (hW : IsWire S F) (hF : ∀ z, F z = true ↔ SortedKeys z) :
    (2*2^h)*h + 2^h*(3*s-2) + (2^h-1) ≤ N S :=
  checkPartialPair_family_lower (Nat.succ_le_of_lt (by positivity)) le_rfl hs hS hW hF

/-- Checker lower bound for any positive number of prefix pairs. -/
theorem checksSorted_partialPair_size_ge {k h s : ℕ}
    (hk0 : 1 ≤ k) (hk : k ≤ 2^h) (hs : 1 ≤ s)
    {C : Circuit (fullSignature 2 Bool) ((2*k)*(h+s)) 1}
    (hC : ChecksSorted B2 C) :
    (2*k)*(h+s) + k*(s-1) - 1 ≤ C.size := by
  let S := gateSet C.program B2
  have hS : SL S := sl_gateSet C.program B2 (fanInAtMost_two_full C.program)
  have hW : IsWire S (fun z => C.eval B2 z 0) := isWire_wireFunction _ _ _
  have hlo := checkPartialPair_family_lower hk0 hk hs hS hW hC
  have hsize : N S ≤ C.size := (N_le_card S).trans
    (by simpa [S,gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin C.size)))))
  refine le_trans ?_ (hlo.trans hsize)
  have e : (2*k)*s + k*(s-1) = k*(3*s-2) + k := by
    rw [show (2*k)*s = k*(2*s) by ac_rfl, ← Nat.mul_add, ← Nat.mul_succ]
    congr 1
    omega
  rw [Nat.mul_add, Nat.add_assoc,e]
  omega

/-- The uniform pair-prefix lower bound for circuits. -/
theorem checksSorted_uniform_size_ge {h s : ℕ} (hs : 1 ≤ s)
    {C : Circuit (fullSignature 2 Bool) ((2*2^h)*(h+s)) 1}
    (hC : ChecksSorted B2 C) :
    (2*2^h)*h + 2^h*(3*s-2) + (2^h-1) ≤ C.size := by
  let S := gateSet C.program B2
  have hS : SL S := sl_gateSet C.program B2 (fanInAtMost_two_full C.program)
  have hW : IsWire S (fun z => C.eval B2 z 0) := isWire_wireFunction _ _ _
  exact (checkUniform_family_lower hs hS hW hC).trans ((N_le_card S).trans
    (by simpa [S,gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin C.size))))))

/-- Padding a checker with leading zero keys charges one class per fixed bit. -/
theorem checkFamily_prefix_padding {m n w B : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (lower : ∀ {S : Finset (BF (m*w))} {f : BF (m*w)}, SL S → IsWire S f →
      (∀ z, f z = true ↔ SortedKeys z) → B ≤ N S)
    {S : Finset (BF (n*w))} {f : BF (n*w)} (hS : SL S) (hf : IsWire S f)
    (hspec : ∀ z, f z = true ↔ SortedKeys z) :
    (n-m)*w + B ≤ N S := by
  obtain ⟨a,rfl⟩ : ∃ a, n = a+2 := ⟨n-2,by omega⟩
  let k := a+2-m
  let T := Finset.univ.image (fun p : Fin k × Fin w =>
    pos (⟨p.1.val,by have := p.1.isLt; dsimp [k] at *; omega⟩ : Fin (a+2)) p.2)
  have ht (i : Fin (a+2)) (l : Fin w) : pos i l ∈ T ↔ i.val < k := by
    constructor
    · intro h
      obtain ⟨⟨j,b⟩,_,he⟩ := Finset.mem_image.mp h
      have hval := congrArg Fin.val (pos_injective he).1
      change j.val = i.val at hval
      exact hval ▸ j.isLt
    · intro hi
      exact Finset.mem_image.mpr ⟨(⟨i.val,hi⟩,l),Finset.mem_univ _,rfl⟩
  have hc : T.card = k*w := by
    dsimp [T]
    rw [Finset.card_image_of_injective _ ?_,Finset.card_univ,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_fin]
    intro x y he
    obtain ⟨hx,hy⟩ := pos_injective he
    exact Prod.ext (Fin.ext (congrArg (fun i : Fin (a+2) => i.val) hx)) hy
  have loss := checkN_prefix_losses hS hf hspec T (by
    intro p hp
    obtain ⟨i,l,rfl⟩ := pos_surjective p
    have := (ht i l).mp hp
    exact ⟨i,l,by dsimp [k] at *; omega,rfl⟩)
  rw [hc] at loss
  let idx (i : Fin (a+2)) (hi : k ≤ i.val) : Fin m :=
    ⟨i.val-k,by have := i.isLt; dsimp [k] at *; omega⟩
  let E (z : Fin (m*w) → Bool) := ofKeys fun (i : Fin (a+2)) (l : Fin w) =>
    if hi : k ≤ i.val then key z (idx i hi) l else false
  have hE (p : Fin ((a+2)*w)) : Atom (fun z => E z p) := by
    obtain ⟨i,l,rfl⟩ := pos_surjective p
    by_cases hi : k ≤ i.val
    · exact Or.inr ⟨pos (idx i hi) l,by funext z; simp [E,hi,key]⟩
    · exact Or.inl ⟨false,by funext z; simp [E,hi]⟩
  have hz (z : Fin (m*w) → Bool) : zeroOn T (E z) = E z := by
    funext p
    obtain ⟨i,l,rfl⟩ := pos_surjective p
    by_cases hi : i.val < k
    · simp [zeroOn,ht,hi,E,show ¬ k ≤ i.val by omega]
    · simp [zeroOn,ht,hi]
  have hk (z : Fin (m*w) → Bool) (i : Fin (a+2)) (hi : k ≤ i.val) :
      key (E z) i = key z (idx i hi) := by
    funext l
    simp [E,hi]
  have hsort (z : Fin (m*w) → Bool) : SortedKeys (E z) ↔ SortedKeys z := by
    constructor
    · intro h i j hij
      let i' : Fin (a+2) := ⟨k+i.val,by have := i.isLt; dsimp [k] at *; omega⟩
      let j' : Fin (a+2) := ⟨k+j.val,by have := j.isLt; dsimp [k] at *; omega⟩
      have hh := h i' j' (show k+i.val ≤ k+j.val by exact Nat.add_le_add_left hij k)
      have hi : k ≤ i'.val := by dsimp [i']; omega
      have hj : k ≤ j'.val := by dsimp [j']; omega
      rw [hk z i' hi,hk z j' hj] at hh
      have ei : idx i' hi = i := Fin.ext (by dsimp [idx,i']; omega)
      have ej : idx j' hj = j := Fin.ext (by dsimp [idx,j']; omega)
      simpa [ei,ej] using hh
    · intro h i j hij
      by_cases hi : k ≤ i.val
      · have hj : k ≤ j.val := hi.trans hij
        rw [hk z i hi,hk z j hj]
        exact h _ _ (Nat.sub_le_sub_right hij k)
      · have hv : val (key (E z) i) = 0 := val_eq_zero (by intro l; simp [E,hi])
        rw [hv]
        exact Nat.zero_le _
  have hl := lower (sl_cmp E hE (sl_cmp _ (zeroOn_atom T) hS))
    (isWire_cmp E hE (isWire_cmp _ (zeroOn_atom T) hf)) (by
      intro z
      change f (zeroOn T (E z)) = true ↔ _
      rw [hz,hspec,hsort])
  have he := N_cmp_le E hE (S.image (precomp (zeroOn T)))
  change k*w + B ≤ N S
  omega

/-- The consecutive pair-prefix bound extends to any arity containing the pairs. -/
theorem checksSorted_partialPair_padded_size_ge {n k h s : ℕ}
    (hk0 : 1 ≤ k) (hk : k ≤ 2^h) (hs : 1 ≤ s) (hn : 2*k ≤ n)
    {C : Circuit (fullSignature 2 Bool) (n*(h+s)) 1} (hC : ChecksSorted B2 C) :
    n*(h+s) + k*(s-1) - 1 ≤ C.size := by
  let S := gateSet C.program B2
  have hS : SL S := sl_gateSet C.program B2 (fanInAtMost_two_full C.program)
  have hW : IsWire S (fun z => C.eval B2 z 0) := isWire_wireFunction _ _ _
  have hm : 2 ≤ 2*k := by omega
  have hlo := checkFamily_prefix_padding hm hn (fun hS hW hF =>
    checkPartialPair_family_lower hk0 hk hs hS hW hF) hS hW hC
  have hsize : N S ≤ C.size := (N_le_card S).trans
    (by simpa [S,gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin C.size)))))
  refine le_trans ?_ (hlo.trans hsize)
  have hc : k*(3*s-2) = (2*k)*s + k*(s-1) - k := by
    rw [show 3*s-2 = 2*s+(s-1)-1 by omega]
    rw [Nat.mul_sub_left_distrib, Nat.mul_add, Nat.mul_one]
    have hh : k*(2*s) = (2*k)*s := by ac_rfl
    omega
  have ha := Nat.mul_le_mul_right (h+s) hn
  rw [Nat.sub_mul, Nat.mul_add (2*k), hc]
  have hb : k ≤ (2*k)*s := by
    have hh := Nat.mul_le_mul_left (2*k) hs
    simp only [Nat.mul_one] at hh
    omega
  rw [Nat.mul_add] at ha
  omega

/-- The uniform bound extends to any arity containing the uniform block. -/
theorem checksSorted_uniform_padded_size_ge {n h s : ℕ} (hs : 1 ≤ s) (hn : 2*2^h ≤ n)
    {C : Circuit (fullSignature 2 Bool) (n*(h+s)) 1} (hC : ChecksSorted B2 C) :
    n*(h+s) + 2^h*(s-1) - 1 ≤ C.size :=
  checksSorted_partialPair_padded_size_ge (Nat.succ_le_of_lt (by positivity)) le_rfl hs hn hC

end SortVsCheck
