module

public import SortVsCheck.AstraAndChain
public import SortVsCheck.Monotone

@[expose] public section

namespace SortVsCheck
open scoped Classical
open Cslib.Circuits

/-- With all other inputs held at an accepting assignment, rejecting single-bit
flips give one restriction loss each, provided one rejecting flip is kept free. -/
theorem losses_of_rejecting_flips {m : ℕ} {S : Finset (BF m)} {f : BF m}
    (hS : SL S) (hW : IsWire S f) (z : Fin m → Bool) (hz : f z = true)
    (free : Fin m) (hfree : f (upd free (!(z free)) z) = false) :
    ∀ T : Finset (Fin m), free ∉ T →
      (∀ t ∈ T, f (upd t (!(z t)) z) = false) →
      N (S.image (precomp (fun x p => if p ∈ T then z p else x p))) + T.card ≤ N S := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ _
    have he : precomp (fun (x : Fin m → Bool) p => if p ∈ (∅ : Finset (Fin m)) then z p else x p) = id := by
      funext f x
      simp [precomp]
    rw [he]; simp
  | @insert t T ht ih =>
    intro hf hflip
    have hne : free ≠ t := fun h => hf (h ▸ Finset.mem_insert_self t T)
    have hfreeT : free ∉ T := fun h => hf (Finset.mem_insert_of_mem h)
    have hprev := ih hfreeT fun i hi => hflip i (Finset.mem_insert_of_mem hi)
    let e := fun (x : Fin m → Bool) p => if p ∈ T then z p else x p
    let R := S.image (precomp e)
    let g := precomp e f
    have he (p : Fin m) : Atom (fun x => e x p) := by
      by_cases hp : p ∈ T
      · exact Or.inl ⟨z p, by funext x; simp [e,hp]⟩
      · exact Or.inr ⟨p, by funext x; simp [e,hp]⟩
    have hbase : e z = z := by funext p; simp [e]
    have hstay (i : Fin m) (hi : i ∉ T) : e (upd i (!(z i)) z) = upd i (!(z i)) z := by
      funext p
      by_cases hp : p = i
      · subst p; simp [e,hi]
      · simp [e,upd_ne hp]
    have hdep (i : Fin m) (hi : i ∉ T) (hr : f (upd i (!(z i)) z) = false) :
        ¬IndepOf i g := by
      intro h
      have hh := h z (!(z i))
      change f (e (upd i (!(z i)) z)) = f (e z) at hh
      rw [hstay i hi,hbase,hr,hz] at hh
      contradiction
    have htdep := hdep t ht (hflip t (Finset.mem_insert_self _ _))
    have hfdep := hdep free hfreeT hfree
    have htriv : ¬Triv g := by
      rintro (⟨c,hc⟩ | ⟨p,c,hc⟩)
      · exact htdep (by rw [hc]; intro _ _; rfl)
      · by_cases hp : p = t
        · exact hfdep (by rw [hc]; intro x b; simp [upd_ne (hp ▸ hne.symm)])
        · exact htdep (by rw [hc]; intro x b; simp [upd_ne hp])
    have hm : g ∈ R := (isWire_cmp _ he hW).resolve_left (fun h => htriv (atom_triv h))
    have hl := kill_one (sl_cmp _ he hS) t (z t) ⟨g,hm,htriv,htdep⟩
    have heq : R.image (precomp (upd t (z t))) =
        S.image (precomp (fun (x : Fin m → Bool) p => if p ∈ insert t T then z p else x p)) := by
      change (S.image _).image _ = _
      rw [Finset.image_image]
      congr 1
      funext f x
      change f (e (upd t (z t) x)) = _
      congr 1
      funext p
      by_cases hp : p = t
      · subst p; simp [e,ht]
      · simp [e,hp,upd_ne hp]
    rw [heq] at hl
    change N (S.image (precomp e)) + T.card ≤ N S at hprev
    rw [Finset.card_insert_of_notMem ht]
    omega

/-- The four-key checker needs at least six gates per bit minus five. -/
theorem checksSorted_four_size_ge_split {w : ℕ} (hw : 2 ≤ w)
    {C : Circuit (fullSignature 2 Bool) (4*w) 1} (hC : ChecksSorted B2 C) :
    6*w-5 ≤ C.size := by
  obtain ⟨u, rfl⟩ : ∃ u, w = u+1 := ⟨w-1, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, u = v+1 := ⟨u-1, by omega⟩
  let suffix := fun (x : Fin (4 * (v+1+1)) → Bool) (i : Fin 4) =>
    fun j : Fin (v+1) => x (pos i j.succ)
  let top := fun i : Fin 4 => decide (2 ≤ i.val)
  let z : Fin (4*(v+1+1)) → Bool := ofKeys fun i =>
    Fin.cons (top i) (fun _ : Fin (v+1) => !(top i))
  let T := Finset.univ.image (fun i : Fin 4 => pos i (0 : Fin (v+1+1)))
  let e := fun (x : Fin (4*(v+1+1)) → Bool) p => if p ∈ T then z p else x p
  let free := pos (1 : Fin 4) (Fin.last v).succ
  have hT (i : Fin 4) (j : Fin (v+1+1)) : pos i j ∈ T ↔ j = 0 := by
    constructor
    · rintro h
      obtain ⟨a,_,he⟩ := Finset.mem_image.mp h
      exact (pos_injective he).2.symm
    · rintro rfl
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hcard : T.card = 4 := by
    dsimp [T]
    rw [Finset.card_image_of_injective _ (fun _ _ h => (pos_injective h).1),
      Finset.card_univ, Fintype.card_fin]
  have hval (x : Fin (4*(v+1+1)) → Bool) (i : Fin 4) :
      val (key x i) = (x (pos i 0)).toNat * 2^(v+1) + val (suffix x i) :=
    val_cons (key x i)
  have htop (i : Fin 4) : z (pos i 0) = top i := by simp [z]
  have hsuf (i : Fin 4) : suffix z i = fun _ => !(top i) := by
    funext j
    simp [suffix,z]
  have hvalue (i : Fin 4) : val (key z i) =
      (top i).toNat * 2^(v+1) + val (fun _ : Fin (v+1) => !(top i)) := by
    rw [hval,htop,hsuf]
  have accepted : SortedKeys z := by
    intro i j hij
    rw [hvalue,hvalue]
    fin_cases i <;> fin_cases j <;> simp [top, val_const_false] at * <;>
      have h := val_const_true (v+1) <;> omega
  have hflip (i : Fin 4) : ¬SortedKeys (upd (pos i 0) (!(z (pos i 0))) z) := by
    intro h
    let x := upd (pos i 0) (!(z (pos i 0))) z
    have hx (a : Fin 4) : val (key x a) =
        (if a = i then !(top a) else top a).toNat * 2^(v+1) +
          val (fun _ : Fin (v+1) => !(top a)) := by
      rw [hval, ← hsuf]
      have hs : suffix x a = suffix z a := by
        funext j
        exact upd_ne (fun he => Fin.succ_ne_zero _ (pos_injective he).2) _ _
      rw [hs]
      by_cases ha : a = i
      · subst a; simp [x,htop]
      · have hp : pos a (0 : Fin (v+1+1)) ≠ pos i 0 :=
          fun h => ha (pos_injective h).1
        simp [x,ha,upd_ne hp,htop]
    have bad (a b : Fin 4) (hab : a ≤ b) := h a b hab
    fin_cases i
    · have hh := bad 0 1 (by decide)
      change val (key x 0) ≤ val (key x 1) at hh
      rw [hx,hx] at hh
      simp [top] at hh
    · have hh := bad 1 2 (by decide)
      change val (key x 1) ≤ val (key x 2) at hh
      rw [hx,hx] at hh
      simp [top,val_const_false] at hh
      have hmax := val_const_true (v+1)
      omega
    · have hh := bad 1 2 (by decide)
      change val (key x 1) ≤ val (key x 2) at hh
      rw [hx,hx] at hh
      simp [top,val_const_false] at hh
      have hmax := val_const_true (v+1)
      have hpow : 2 ≤ 2^(v+1) := by
        rw [pow_succ]
        have : 0 < 2^v := by positivity
        omega
      omega
    · have hh := bad 2 3 (by decide)
      change val (key x 2) ≤ val (key x 3) at hh
      rw [hx,hx] at hh
      simp [top,val_const_false] at hh
  have hfree : ¬SortedKeys (upd free (!(z free)) z) := by
    intro hs
    let x := upd free (!(z free)) z
    have hh := hs 0 1 (by decide)
    change val (key x 0) ≤ val (key x 1) at hh
    rw [hval,hval] at hh
    have htop' (i : Fin 4) : x (pos i 0) = top i := by
      rw [show x (pos i 0) = z (pos i 0) from upd_ne
        (fun he => Fin.succ_ne_zero _ (pos_injective he).2.symm) _ _, htop]
    rw [htop',htop'] at hh
    have h0 : suffix x 0 = fun _ => true := by
      rw [← show suffix z 0 = (fun _ => true) from hsuf 0]
      funext j
      exact upd_ne (fun he => (by decide : (0 : Fin 4) ≠ 1) (pos_injective he).1) _ _
    rw [h0] at hh
    simp only [show top 0 = false from rfl, show top 1 = false from rfl,
      Bool.toNat_false, zero_mul, zero_add] at hh
    have hmax := val_const_true (v+1)
    have hlt := val_lt (suffix x 1)
    have heq : val (suffix x 1) = val (fun _ : Fin (v+1) => true) := by omega
    have hf := congrFun (val_injective heq) (Fin.last v)
    change x free = true at hf
    have hzfree : z free = true := congrFun (hsuf 1) _
    simp [x, hzfree] at hf
  let S := gateSet C.program B2
  let F := fun x => C.eval B2 x 0
  have hS : SL S := sl_gateSet C.program B2 (fanInAtMost_two_full C.program)
  have hW : IsWire S F := isWire_wireFunction _ _ _
  have reject (x) (h : ¬SortedKeys x) : F x = false := by
    cases he : F x
    · rfl
    · exact (h ((hC x).mp he)).elim
  have hl := losses_of_rejecting_flips hS hW z ((hC z).mpr accepted) free
    (reject _ hfree) T (fun h => Fin.succ_ne_zero _ ((hT 1 _).mp h)) (by
      intro t ht
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
      exact reject _ (hflip i))
  rw [hcard] at hl
  let f := LEG (fun j : Fin (v+1) => pos (0 : Fin 4) j.succ) (fun j => pos (1 : Fin 4) j.succ)
  let g := LEG (fun j : Fin (v+1) => pos (2 : Fin 4) j.succ) (fun j => pos (3 : Fin 4) j.succ)
  have he : precomp e F = fun x => f x && g x := by
    funext x
    have hv (i : Fin 4) : val (key (e x) i) =
        (top i).toNat * 2^(v+1) + val (suffix x i) := by
      rw [hval]
      have hh : e x (pos i 0) = top i := by simp [e,hT,htop]
      have hsf : suffix (e x) i = suffix x i := by
        funext j
        simp [suffix,e,hT]
      rw [hh,hsf]
    change F (e x) = (f x && g x)
    rw [Bool.eq_iff_iff, hC, Bool.and_eq_true]
    change SortedKeys (e x) ↔
      decide (val (suffix x 0) ≤ val (suffix x 1)) = true ∧
      decide (val (suffix x 2) ≤ val (suffix x 3)) = true
    simp only [decide_eq_true_eq, SortedKeys]
    constructor
    · intro h
      have h01 := h 0 1 (by decide)
      have h23 := h 2 3 (by decide)
      rw [hv,hv] at h01 h23
      exact ⟨by simpa [top] using h01, by simpa [top] using h23⟩
    · rintro ⟨h01,h23⟩ i j hij
      rw [hv,hv]
      have h0 := val_lt (suffix x 0)
      have h1 := val_lt (suffix x 1)
      fin_cases i <;> fin_cases j <;> simp [top] at * <;> omega
  have atomE (p : Fin (4*(v+1+1))) : Atom (fun x => e x p) := by
    by_cases hp : p ∈ T
    · exact Or.inl ⟨z p, by funext x; simp [e,hp]⟩
    · exact Or.inr ⟨p, by funext x; simp [e,hp]⟩
  have hwire := isWire_cmp _ atomE hW
  rw [he] at hwire
  have chain (a b : Fin 4) (h : a ≠ b) :
      Ch 3 (LEG (fun j : Fin (v+1) => pos a j.succ) (fun j : Fin (v+1) => pos b j.succ))
        (3*v+1) 1 :=
    ch_LEG (by decide) v _ _
      (fun _ _ he => Fin.succ_injective _ (pos_injective he).2)
      (fun _ _ he => Fin.succ_injective _ (pos_injective he).2)
      (fun _ _ he => h (pos_injective he).1)
  have cf := chain 0 1 (by decide)
  have cg := chain 2 3 (by decide)
  have hd : ∀ t, IndepOf t f ∨ IndepOf t g := by
    intro t
    obtain ⟨i,j,rfl⟩ := pos_surjective t
    fin_cases i
    · exact Or.inr (LEG_indep (fun _ h => (by decide : (2 : Fin 4) ≠ 0) (pos_injective h).1)
        (fun _ h => (by decide : (3 : Fin 4) ≠ 0) (pos_injective h).1))
    · exact Or.inr (LEG_indep (fun _ h => (by decide : (2 : Fin 4) ≠ 1) (pos_injective h).1)
        (fun _ h => (by decide : (3 : Fin 4) ≠ 1) (pos_injective h).1))
    · exact Or.inl (LEG_indep (fun _ h => (by decide : (0 : Fin 4) ≠ 2) (pos_injective h).1)
        (fun _ h => (by decide : (1 : Fin 4) ≠ 2) (pos_injective h).1))
    · exact Or.inl (LEG_indep (fun _ h => (by decide : (0 : Fin 4) ≠ 3) (pos_injective h).1)
        (fun _ h => (by decide : (1 : Fin 4) ≠ 3) (pos_injective h).1))
  have low := ch_and_lower_disjoint _ _ le_rfl (sl_cmp _ atomE hS) f g _ _ _ _ cf cg
    (fun h => cf.not_triv (by decide) (by omega) (.inl h))
    (fun h => cg.not_triv (by decide) (by omega) (.inl h)) hwire hd
  change N (S.image (precomp e)) + 4 ≤ N S at hl
  have size : N S ≤ C.size := (N_le_card S).trans
    (by simpa [S,gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin C.size)))))
  omega

end SortVsCheck
