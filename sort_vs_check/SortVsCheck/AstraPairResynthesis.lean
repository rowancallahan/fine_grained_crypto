module

public import SortVsCheck.CmpB2Slope3
public import SortVsCheck.OneBitBetter

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

/-- Conditional pair step for a minimum family. The residual may be
resynthesized from scratch, with no requirement that the restricted original
family itself lose four classes. Minimality is for the fixed input arity
and function. -/
def PairResynthesisOpen : Prop :=
  ∀ (m : ℕ) (f : BF m) (n : ℕ), Ch 4 f n 0 → 8 ≤ n →
    ∀ S : Finset (BF m), SL S → IsWire S f →
      (∀ T : Finset (BF m), SL T → IsWire T f → N S ≤ N T) →
      ∃ (a b : Fin m) (α β : Bool) (n' : ℕ) (T : Finset (BF m)), a ≠ b ∧
        Ch 4 (fixv b β (fixv a α f)) n' 0 ∧ n' + 4 = n ∧ SL T ∧
        IsWire T (fixv b β (fixv a α f)) ∧ N T + 4 ≤ N S

/-- A minimum family has no nontrivial wire depending on an input ignored
by the output. Fixing that input would preserve the output and lower cost. -/
theorem minimum_family_indep {m : ℕ} {f : BF m} {S : Finset (BF m)}
    (hS : SL S) (hW : IsWire S f)
    (hmin : ∀ T : Finset (BF m), SL T → IsWire T f → N S ≤ N T)
    {t : Fin m} (ht : IndepOf t f) {g : BF m} (hg : g ∈ S) (hnt : ¬Triv g) :
    IndepOf t g := by
  by_contra hn
  have loss := kill_one hS t false ⟨g,hg,hnt,hn⟩
  have he : precomp (upd t false) f = f := funext (fun z => ht z false)
  have hw := isWire_cmp _ (upd_atom t false) hW
  rw [he] at hw
  have hle := hmin _ (sl_cmp _ (upd_atom t false) hS) hw
  omega

/-- In the pair resynthesis hypothesis it suffices to consider minimum
families whose nontrivial wires use only essential inputs of the output. -/
theorem pairResynthesisOpen_of_support
    (H : ∀ (m : ℕ) (f : BF m) (n : ℕ), Ch 4 f n 0 → 8 ≤ n →
      ∀ S : Finset (BF m), SL S → IsWire S f →
        (∀ T : Finset (BF m), SL T → IsWire T f → N S ≤ N T) →
        (∀ t, IndepOf t f → ∀ g ∈ S, ¬Triv g → IndepOf t g) →
        ∃ (a b : Fin m) (α β : Bool) (n' : ℕ) (T : Finset (BF m)), a ≠ b ∧
          Ch 4 (fixv b β (fixv a α f)) n' 0 ∧ n' + 4 = n ∧ SL T ∧
          IsWire T (fixv b β (fixv a α f)) ∧ N T + 4 ≤ N S) :
    PairResynthesisOpen := by
  intro m f n hf hn S hs hw hmin
  exact H m f n hf hn S hs hw hmin
    (fun _ ht _ hg hnt => minimum_family_indep hs hw hmin ht hg hnt)

/-- The former universal image-loss hypothesis implies the resynthesis
hypothesis by using the restricted family itself. -/
theorem pairResynthesisOpen_of_pairKill (H : PairKillOpen) : PairResynthesisOpen := by
  intro m f n hf hn S hS hW _
  obtain ⟨a, b, α, β, n', hab, hchain, hn', hcost⟩ := H m S hS f n hf (by omega) hW
  exact ⟨a, b, α, β, n', _, hab, hchain, hn',
    sl_cmp _ (upd_atom b β) (sl_cmp _ (upd_atom a α) hS),
    isWire_cmp _ (upd_atom b β) (isWire_cmp _ (upd_atom a α) hW), hcost⟩

/-- Majority alone requires four classes. The first three classes are
obtained in derivation order and excluded by the majority shape lemma. -/
theorem majority_family_four {S : Finset (BF 3)} (hS : SL S) (hw : IsWire S (thr 3 2)) :
    4 ≤ N S := by
  have hnt : ¬Triv (thr 3 2) := thr2_not_triv 0
  have hm := hw.resolve_left (fun h => hnt (atom_triv h))
  obtain ⟨S0,op,u,v,_,hu,hv,h0,hg,hgt⟩ :=
    sl_first hS (fun f => ¬Triv f) ⟨_,hm,hnt⟩
  have ht (w) (hh : IsWire S0 w) : Triv w :=
    hh.elim atom_triv (fun hh => not_not.mp (h0 w hh))
  obtain ⟨x,y,G,hxy,he⟩ := two_var op (ht _ hu) (ht _ hv) hgt
  rw [he] at hg hgt
  let g : BF 3 := fun z => G (z x) (z y)
  have gshape : Q2shape x y G g := Or.inr ⟨_,fun a _ => a,isLeaf_lit x,rfl⟩
  have majne {q : BF 3} (hq : Q2shape x y G q) {w : BF 3}
      (hh : LeafW w ∨ ClsW g w ∨ ClsW q w) : norm (thr 3 2) ≠ norm w := by
    intro h
    rcases norm_eq_cases h with h | h
    · exact noMaj hxy G hq hh hh (fun a _ => a) h
    · exact noMaj hxy G hq hh hh (fun a _ => !a) h
  have mg : norm (thr 3 2) ≠ norm g := majne gshape (Or.inr (Or.inl ⟨id,rfl⟩))
  obtain ⟨S1,op,u,v,_,hu,hv,h1,hq,hqt,hqg⟩ :=
    sl_first hS (fun f => ¬Triv f ∧ norm f ≠ norm g) ⟨_,hm,hnt,mg⟩
  have k1 (w) (hh : IsWire S1 w) : LeafW w ∨ ClsW g w := by
    by_cases ht : Triv w
    · exact Or.inl (leafW_of_triv ht)
    have hw := hh.resolve_left (fun h => ht (atom_triv h))
    exact Or.inr (clsW_of_norm (by by_contra hn; exact h1 w hw ⟨ht,hn⟩))
  let q : BF 3 := fun z => op (u z) (v z)
  have hshape : Q2shape x y G q := q2shape_of_wires (k1 u hu) (k1 v hv) op
  have mq : norm (thr 3 2) ≠ norm q := majne hshape (Or.inr (Or.inr ⟨id,rfl⟩))
  obtain ⟨S2,op',u',v',_,hu',hv',h2,hr,⟨hrt,hrg⟩,hrq⟩ :=
    sl_first hS (fun f => (¬Triv f ∧ norm f ≠ norm g) ∧ norm f ≠ norm q)
      ⟨_,hm,⟨hnt,mg⟩,mq⟩
  have k2 (w) (hh : IsWire S2 w) : LeafW w ∨ ClsW g w ∨ ClsW q w := by
    by_cases ht : Triv w
    · exact Or.inl (leafW_of_triv ht)
    have hw := hh.resolve_left (fun h => ht (atom_triv h))
    by_cases hg : norm w = norm g
    · exact Or.inr (Or.inl (clsW_of_norm hg))
    exact Or.inr (Or.inr (clsW_of_norm (by by_contra hn; exact h2 w hw ⟨⟨ht,hg⟩,hn⟩)))
  have mr : norm (thr 3 2) ≠ norm (fun z => op' (u' z) (v' z)) := by
    intro h
    rcases norm_eq_cases h with h | h
    · exact noMaj hxy G hshape (k2 _ hu') (k2 _ hv') op' h
    · exact noMaj hxy G hshape (k2 _ hu') (k2 _ hv') (fun a b => !op' a b) h
  have h := N_ge_of_list S [thr 3 2,g,q,fun z => op' (u' z) (v' z)]
    (by
      intro f hf
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [⟨hm,hnt⟩,⟨hg,hgt⟩,⟨hq,hqt⟩,⟨hr,hrt⟩])
    (by
      simp only [List.map,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,
        not_or,List.nodup_nil,and_true,not_false_eq_true]
      exact ⟨⟨mg,mq,mr⟩,⟨hqg.symm,hrg.symm⟩,hrq.symm⟩)
  simpa using h

private theorem signedProjection_family {n m : ℕ}
    (e : (Fin n → Bool) → (Fin m → Bool)) (he : ∀ p, Triv (fun z => e z p))
    {S : Finset (BF m)} (hS : SL S) : SL (S.image (precomp e)) := by
  have wire {T : Finset (BF m)} {f : BF m} (hf : IsWire T f) :
      ∃ (u : BF n) (φ : Bool → Bool), IsWire (T.image (precomp e)) u ∧
        precomp e f = fun z => φ (u z) := by
    rcases hf with (⟨b,rfl⟩ | ⟨p,rfl⟩) | hm
    · exact ⟨_,id,.inl (.inl ⟨b,rfl⟩),rfl⟩
    · rcases he p with ⟨b,hb⟩ | ⟨j,b,hb⟩
      · exact ⟨_,id,.inl (.inl ⟨b,hb⟩),rfl⟩
      · exact ⟨fun z => z j,xor b,.inl (.inr ⟨j,rfl⟩),hb⟩
    · exact ⟨_,id,.inr (Finset.mem_image_of_mem _ hm),rfl⟩
  induction hS with
  | empty => simp only [Finset.image_empty]; exact SL.empty
  | step op u v T hu hv ih =>
    obtain ⟨a,p,ha,ep⟩ := wire hu
    obtain ⟨b,q,hb,eq⟩ := wire hv
    rw [Finset.image_insert]
    have heq : precomp e (fun z => op (u z) (v z)) = fun z => op (p (a z)) (q (b z)) := by
      funext z
      exact congrArg₂ op (congrFun ep z) (congrFun eq z)
    rw [heq]
    exact SL.step (fun x y => op (p x) (q y)) a b ih ha hb

private theorem signedProjection_cost {n m : ℕ}
    (e : (Fin n → Bool) → (Fin m → Bool)) (he : ∀ p, Triv (fun z => e z p))
    (S : Finset (BF m)) : N (S.image (precomp e)) ≤ N S := by
  have ht {f : BF m} (h : Triv f) : Triv (precomp e f) := by
    rcases h with ⟨b,rfl⟩ | ⟨p,b,rfl⟩
    · exact Or.inl ⟨b,rfl⟩
    · exact triv_comp (xor b) (he p)
  let A := (S.image norm).filter (fun f => ¬Triv f)
  have hsub : ((S.image (precomp e)).image norm).filter (fun f => ¬Triv f) ⊆
      A.image (fun f => norm (precomp e f)) := by
    intro q hq
    obtain ⟨⟨_,⟨f,hf,rfl⟩,rfl⟩,hnt⟩ := by
      simpa only [Finset.mem_filter,Finset.mem_image] using hq
    have hnf : ¬Triv (norm f) := fun hf' => hnt (triv_norm.mpr (ht (triv_norm.mp hf')))
    exact Finset.mem_image.mpr ⟨norm f,
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hf,hnf⟩,norm_cmp_norm e f⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- A single pair level with a nonconstant trivial tail needs four classes,
including under arbitrary signs and in the presence of extra inputs. -/
theorem ch_one_pair_four {m : ℕ} {f : BF m} {S : Finset (BF m)}
    (h : Ch 4 f 4 0) (hS : SL S) (hw : IsWire S f) : 4 ≤ N S := by
  have hnt := h.not_triv (by decide) (by decide)
  cases h with
  | pair hab hC ha hb hR =>
    cases hR with
    | triv ht =>
      rcases ht with ⟨d,rfl⟩ | ⟨c,s,rfl⟩
      · exact (hC ⟨_,rfl⟩).elim
      rename_i a b pa pb
      have dep : ¬IndepOf c (fun (z : Fin m → Bool) => xor s (z c)) := by
        intro h
        have hh := h (fun _ => false) true
        simp at hh
      have hca : c ≠ a := fun e => dep (e ▸ ha)
      have hcb : c ≠ b := fun e => dep (e ▸ hb)
      let E (z : Fin 3 → Bool) (p : Fin m) :=
        if p = a then xor (!pa) (z 0) else if p = b then xor pb (z 1)
        else if p = c then xor s (z 2) else false
      have he (p : Fin m) : Triv (fun z => E z p) := by
        by_cases hpa : p = a
        · exact Or.inr ⟨0, !pa,by funext z; simp [E,hpa]⟩
        · by_cases hpb : p = b
          · exact Or.inr ⟨1,pb,by funext z; simp [E,hpb,hab.symm]⟩
          · by_cases hpc : p = c
            · exact Or.inr ⟨2,s,by funext z; simp [E,hpc,hca,hcb]⟩
            · exact Or.inl ⟨false,by funext z; simp [E,hpa,hpb,hpc]⟩
      have hf : precomp E (prl a b pa pb (fun z => xor s (z c))) = thr 3 2 := by
        funext z
        rw [thr3_2']
        change prl a b pa pb (fun z => xor s (z c)) (E z) = _
        simp only [prl,E,hab.symm,hca,hcb,ite_true,ite_false]
        cases pa <;> cases pb <;> cases s <;> cases z 0 <;> cases z 1 <;> cases z 2 <;> rfl
      have hmem := hw.resolve_left (fun hA => hnt (atom_triv hA))
      have hW : IsWire (S.image (precomp E)) (thr 3 2) :=
        Or.inr (hf ▸ Finset.mem_image_of_mem (precomp E) hmem)
      exact (majority_family_four (signedProjection_family E he hS) hW).trans
        (signedProjection_cost E he S)

private theorem ch_four_weight_mod {m : ℕ} {f : BF m} {n s : ℕ}
    (h : Ch 4 f n s) : n % 4 = s % 4 := by
  induction h <;> omega

/-- The conditional pair resynthesis step and unconditional single removal
give the weight-four chain lower bound. -/
theorem ch_lower_four_of_pairResynthesis (H : PairResynthesisOpen) {m : ℕ} : ∀ (k : ℕ) (S : Finset (BF m)), N S ≤ k →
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
    by_cases hn4 : n = 4
    · subst n
      exact ch_one_pair_four h hS hW
    have hmod := ch_four_weight_mod h
    have hn8 : 8 ≤ n := by omega
    let P (j : ℕ) := ∃ T : Finset (BF m), SL T ∧ IsWire T f ∧ N T = j
    have hex : ∃ j, P j := ⟨N S, S, hS, hW, rfl⟩
    obtain ⟨T, hT, hTW, hTN⟩ := Nat.find_spec hex
    have hmin (U : Finset (BF m)) (hU : SL U) (hUW : IsWire U f) : N T ≤ N U :=
      hTN ▸ Nat.find_min' hex ⟨U, hU, hUW, rfl⟩
    have htS := hmin S hS hW
    obtain ⟨a, b, α, β, n', U, _, h1, hn', hU, hUW, hcost⟩ :=
      H m f n h hn8 T hT hTW hmin
    have hlow := ih (N U) (by omega) U le_rfl hU _ _ _ h1 hUW
    omega

/-- Conditional comparator bound from minimum-family pair resynthesis. -/
theorem cmpLowerOpen_four_of_pairResynthesis (H : PairResynthesisOpen) :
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
  have h1 := ch_lower_four_of_pairResynthesis H _ _ le_rfl hSL _ _ _ (ch_LE_four w') hW
  have hc : (gateSet C.program B2).card ≤ C.size := by
    simpa [gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin C.size)))
      (f := fun j => C.program.gateFunction B2 j))
  have := (N_le_card (gateSet C.program B2)).trans hc
  show 4 * (w' + 1) - 3 ≤ C.size
  omega

/-- `PairResynthesisOpen` gives `TwoKeyCheckerTarget` (`4w - 3`) for every `w`. -/
theorem twoKeyCheckerTarget_of_pairResynthesis (H : PairResynthesisOpen) : ∀ w, TwoKeyCheckerTarget w :=
  cmpLowerOpen_four_iff.1 (cmpLowerOpen_four_of_pairResynthesis H)

end SortVsCheck
