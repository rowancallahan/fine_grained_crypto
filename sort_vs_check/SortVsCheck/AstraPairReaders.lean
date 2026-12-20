module

public import SortVsCheck.TwoKeyCore
public import SortVsCheck.AstraPairFormulaLower

@[expose] public section

namespace SortVsCheck
open scoped Classical

/-- A single-coordinate fixing in a seven-class family can eliminate
at most two reader classes. -/
theorem canonicalTwoPair_readers_le_two (L : List (BF 5))
    (hS : SL L.toFinset) (hw : IsWire L.toFinset canonicalTwoPair)
    (hN : N L.toFinset ≤ 7) (i : Fin 5) :
    (RK (fun t => t = i) L).card ≤ 2 := by
  have hl := readers_drop (upd i false) (upd_atom i false) (fun t => t = i)
    (by intro t ht; subst t; exact ⟨false,fun _ => upd_same _ _ _⟩)
    L ∅ (by simp) (by simp)
  simp only [Finset.union_empty] at hl
  have h := canonicalTwoPair_fix_loss_le_two i false hS hw hN
  omega

/-- Every coordinate is essential for the canonical nested majority. -/
theorem canonicalTwoPair_essential (i : Fin 5) : ¬IndepOf i canonicalTwoPair := by
  intro hi
  let j : Fin 5 := if i = 0 then 1 else 0
  have hij : i ≠ j := by
    by_cases he : i = 0
    · simp [j,he]
    · simp [j,he]
  obtain ⟨t,z,hit,hjt,hw⟩ := canonicalTwoPair_majority_witness i j hij
  let row (a : Bool) (k : Fin 5) :=
    if k = i then a else if k = j then true else if k = t then false else z k
  have hs : upd i true (row false) = row true := by
    funext k
    by_cases hk : k = i
    · subst k; simp [row]
    · simp [row,hk,upd_ne hk]
  have hh := hi (row false) true
  change canonicalTwoPair (upd i true (row false)) = canonicalTwoPair (row false) at hh
  rw [hs,hw true true false,hw false true false] at hh
  contradiction

/-- An essential output input has a nontrivial reader class in every
derivation order for that output. -/
theorem readers_nonempty_of_essential {m : ℕ} (L : List (BF m)) (hL : SLOrder L)
    {f : BF m} (hf : f ∈ L.toFinset) (hnt : ¬Triv f) {t : Fin m}
    (hdep : ¬IndepOf t f) : (RK (fun i => i = t) L).Nonempty := by
  let P (i : ℕ) := ∃ g, L[i]? = some g ∧ ¬Triv g ∧ ¬IndepOf t g
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp (List.mem_toFinset.mp hf)
  have hex : ∃ i, P i := ⟨j,f,hj,hnt,hdep⟩
  obtain ⟨g,hg,hgt,hgi⟩ := Nat.find_spec hex
  let i := Nat.find hex
  change L[i]? = some g at hg
  have earlier (w : BF m) (hw : w ∈ L.take i) (ht : ¬IndepOf t w) : Triv w := by
    by_contra hn
    obtain ⟨j,hji,hj⟩ := exists_getElem?_of_mem_take hw
    exact Nat.find_min hex hji ⟨w,hj,hn,ht⟩
  have lit (w : BF m) (hw : Atom w ∨ w ∈ L.take i) (ht : ¬IndepOf t w) :
      ∃ b, w = fun z => xor b (z t) := by
    have hT := hw.elim atom_triv (fun hw => earlier w hw ht)
    rcases hT with ⟨b,rfl⟩ | ⟨j,b,rfl⟩
    · exact (ht (by intro z c; rfl)).elim
    · by_cases hj : j = t
      · subst j
        exact ⟨b,rfl⟩
      · exact (ht (by intro z c; simp [upd_ne hj])).elim
  have first (w : BF m) (hw : w ∈ L.take i) : norm w ≠ norm g := by
    intro he
    have hwt : ¬Triv w := fun ht => hgt ((triv_congr he).mp ht)
    have hwi : ¬IndepOf t w := by
      intro h
      rcases norm_eq_cases he with e | e
      · exact hgi (e ▸ h)
      · apply hgi
        intro z c
        have hh := h z c
        rw [e] at hh
        simpa using congrArg Bool.not hh
    exact hwt (earlier w hw hwi)
  obtain ⟨op,u,v,hu,hv,hgdef⟩ := hL i g hg
  have hreader : ReaderCond (fun i => i = t) (L.take i) g := by
    by_cases hu' : IndepOf t u
    · have hv' : ¬IndepOf t v := by
        intro hh
        apply hgi
        intro z c
        simp only [hgdef,hu' z c,hh z c]
      obtain ⟨b,hb⟩ := lit v hv hv'
      exact ⟨t,fun a b => op b a,b,u,rfl,by rw [hgdef,hb],hu⟩
    · obtain ⟨b,hb⟩ := lit u hu hu'
      exact ⟨t,op,b,v,rfl,by rw [hgdef,hb],hv⟩
  refine ⟨norm g,Finset.mem_filter.mpr ⟨?_,i,g,hg,rfl,hgt,hreader,first⟩⟩
  exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr (List.mem_of_getElem? hg))

theorem canonicalTwoPair_readers_nonempty (L : List (BF 5)) (hL : SLOrder L)
    (hw : IsWire L.toFinset canonicalTwoPair) (i : Fin 5) :
    (RK (fun t => t = i) L).Nonempty := by
  have hnt : ¬Triv canonicalTwoPair := by
    rintro (⟨b,he⟩ | ⟨p,b,he⟩)
    · exact canonicalTwoPair_essential 0 (by rw [he]; intro _ _; rfl)
    · let j : Fin 5 := if p = 0 then 1 else 0
      have hpj : p ≠ j := by by_cases hp : p = 0 <;> simp [j,hp]
      exact canonicalTwoPair_essential j (by rw [he]; intro z c; simp [upd_ne hpj])
  exact readers_nonempty_of_essential L hL
    (hw.resolve_left (fun ha => hnt (atom_triv ha))) hnt (canonicalTwoPair_essential i)

end SortVsCheck
