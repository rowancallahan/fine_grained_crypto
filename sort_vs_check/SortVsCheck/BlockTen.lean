module

public import SortVsCheck.TopBlock3Seq
public import SortVsCheck.BlockSeq3
public import SortVsCheck.TopSixRefute
public import SortVsCheck.TopFiveRefute
public import SortVsCheck.MidFive

@[expose] public section

/-!
# `TopBlock2`, `MidSeq 6`, `MidSeq 7`, `MidSeqMax 6`, `MidSeqMax 7`, `TopSeq 4` are false

`blockTen4`: a 36-gate width-4 two-key sorter built from nested masked majorities
(level-1 readers `a1 ⊕ a3`, `b1 ⊕ a3`; top readers `a0 ⊕ b3`, `b0 ⊕ b3`; the lower comparison is
passed up as OR/AND shares and re-masked by `d3 = a3 ⊕ b3`). At both values the top tie loses
exactly 4 and the level-1 tie exactly 6; every top block tie keeps 26 of 36 classes (loses 10).
`blockTen4p` = `blockTen4` plus the gate `a1 ⊕ a2`: level-1 tie loses exactly 7, block ties 11.
Finite facts by `decide +kernel`. Bridges: `length_le_N_blk` (block-tie class count from tables),
`lost_ge` (trivial-on-cube gates are lost), generic `midSeq_refute` etc.
-/
namespace SortVsCheck.CircTest
open SortVsCheck
open scoped Classical

def blkMask (n : Nat) (c0 c1 : Bool) : Nat := tieMask n 0 c0 &&& tieMask n 1 c1

theorem blk_low {w : ℕ} (c0 c1 : Bool) (z' : Fin (2 * (w + 1)) → Bool) (i : Fin 2) (k : Fin (w + 1)) :
    blk w c0 c1 z' (pos i k.succ.succ) = z' (pos i k) := by
  unfold blk
  rw [← Fin.succAbove_zero_apply (n := w + 2) k.succ, embIns_succAbove,
    ← Fin.succAbove_zero_apply (n := w + 1) k, embIns_succAbove]

theorem blk_rows {w : ℕ} {c0 c1 : Bool} {r : Nat} (h0 : r.testBit 0 = c0) (h1 : r.testBit 1 = c0)
    (h2 : r.testBit 2 = c1) (h3 : r.testBit 3 = c1) : ∃ z', blk w c0 c1 z' = zOf (w + 3) r := by
  refine ⟨ofKeys fun i k => r.testBit (2 * ((k : Nat) + 2) + i), ?_⟩
  funext p
  obtain ⟨i, l, rfl⟩ := pos_surjective p
  cases l using Fin.cases with
  | zero =>
    unfold blk
    rw [embIns_same]
    simp only [zOf, ofKeys_pos]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with h | h <;> subst h <;> simp_all
  | succ l =>
    cases l using Fin.cases with
    | zero =>
      unfold blk
      rw [← Fin.succAbove_zero_apply (n := w + 2) (0 : Fin (w + 2)), embIns_succAbove, embIns_same]
      simp only [zOf, ofKeys_pos]
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with h | h <;> subst h <;> simp_all
    | succ l =>
      rw [blk_low]
      simp [zOf]

theorem bits_on_blk {w : Nat} {gs : List (Nat × Nat × Nat)} (c0 c1 : Bool) (u v : Nat) (d : Bool)
    (h : ∀ z', nodeF (w + 3) gs u (blk w c0 c1 z') = xor d (nodeF (w + 3) gs v (blk w c0 c1 z'))) :
    constOn (blkMask (2 * (w + 3)) c0 c1)
      ((evalC (2 * (w + 3)) gs)[u]! ^^^ (evalC (2 * (w + 3)) gs)[v]!) = true := by
  apply constOn_of_bits (d := d)
  intro r hm
  rw [blkMask, Nat.testBit_and, tieMask_testBitC, tieMask_testBitC] at hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  obtain ⟨⟨hr, h0, h1⟩, ⟨_, h2, h3⟩⟩ := hm
  obtain ⟨z', hz⟩ := blk_rows (w := w) (by simpa using h0) (by simpa using h1) (by simpa using h2) (by simpa using h3)
  have := h z'
  rw [hz, nodeF_table, nodeF_table, rowOf_zOf hr] at this
  rw [Nat.testBit_xor, this]
  cases d <;> simp

theorem const_on_blk {w : Nat} {gs : List (Nat × Nat × Nat)} (c0 c1 : Bool) (u : Nat) (d : Bool)
    (h : ∀ z', nodeF (w + 3) gs u (blk w c0 c1 z') = d) :
    constOn (blkMask (2 * (w + 3)) c0 c1) (evalC (2 * (w + 3)) gs)[u]! = true := by
  apply constOn_of_bits (d := d)
  intro r hm
  rw [blkMask, Nat.testBit_and, tieMask_testBitC, tieMask_testBitC] at hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  obtain ⟨⟨hr, h0, h1⟩, ⟨_, h2, h3⟩⟩ := hm
  obtain ⟨z', hz⟩ := blk_rows (w := w) (by simpa using h0) (by simpa using h1) (by simpa using h2) (by simpa using h3)
  have := h z'
  rwa [hz, nodeF_table, rowOf_zOf hr] at this

/-- **Block-tie class count from tables.** -/
theorem card_le_N_blk {w : Nat} {gs : List (Nat × Nat × Nat)} (hwf : WF (2 * (w + 3)) gs)
    (c0 c1 : Bool) (I : Finset Nat) (hI : ∀ i ∈ I, i < gs.length)
    (hnt : ∀ i ∈ I, resNontriv (2 * (w + 3)) (evalC (2 * (w + 3)) gs) (blkMask (2 * (w + 3)) c0 c1) i = true)
    (hds : ∀ i ∈ I, ∀ i' ∈ I, i ≠ i' →
      resDistinct (2 * (w + 3)) (evalC (2 * (w + 3)) gs) (blkMask (2 * (w + 3)) c0 c1) i i' = true) :
    I.card ≤ N ((SD (w + 3) gs).image (precomp (blk w c0 c1))) := by
  let φ : Nat → BF (2 * (w + 1)) := fun i => norm (precomp (blk w c0 c1) (nodeF (w + 3) gs (2 * (w + 3) + i)))
  have inj : Set.InjOn φ I := by
    intro i hi i' hi' e
    by_contra hne
    have hd := hds i hi i' hi' hne
    simp only [resDistinct, Bool.not_eq_true'] at hd
    rcases norm_eq_cases e with h | h
    · have := bits_on_blk (gs := gs) c0 c1 (2 * (w + 3) + i) (2 * (w + 3) + i') false (fun z' => by have := congrFun h z'; simp only [precomp] at this; simp [this])
      rw [this] at hd; exact absurd hd (by decide)
    · have := bits_on_blk (gs := gs) c0 c1 (2 * (w + 3) + i) (2 * (w + 3) + i') true (fun z' => by have := congrFun h z'; simp only [precomp] at this; simp [this])
      rw [this] at hd; exact absurd hd (by decide)
  have sub : I.image φ ⊆ (((SD (w + 3) gs).image (precomp (blk w c0 c1))).image norm).filter
      (fun f => ¬Triv f) := by
    intro f hf
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hf
    simp only [Finset.mem_filter, Finset.mem_image]
    refine ⟨⟨_, ⟨nodeF (w + 3) gs (2 * (w + 3) + i), ?_, rfl⟩, rfl⟩, ?_⟩
    · simp only [SD, List.mem_toFinset, List.mem_map, List.mem_range]
      exact ⟨i, hI i hi, rfl⟩
    · intro hT
      rw [triv_norm] at hT
      have hn := hnt i hi
      simp only [resNontriv, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range] at hn
      rcases hT with ⟨b, hb⟩ | ⟨q, b, hq⟩
      · have := const_on_blk (gs := gs) c0 c1 (2 * (w + 3) + i) b (fun z' => by have := congrFun hb z'; simpa [precomp] using this)
        rw [this] at hn; exact absurd hn.1 (by decide)
      · obtain ⟨i', k, rfl⟩ := pos_surjective q
        have hv : 2 * ((k.succ.succ : Fin (w + 3)) : Nat) + i' < 2 * (w + 3) := by
          have := k.succ.succ.isLt; omega
        have := bits_on_blk (gs := gs) c0 c1 (2 * (w + 3) + i) (2 * ((k.succ.succ : Fin (w + 3)) : Nat) + i') b (fun z' => by
          have h1 := congrFun hq z'
          simp only [precomp] at h1
          rw [h1, nodeF_input hwf hv]
          simp only
          rw [zb_pos, blk_low])
        have h2 := hn.2 _ hv
        rw [this] at h2; exact absurd h2 (by decide)
  calc I.card = (I.image φ).card := (Finset.card_image_of_injOn inj).symm
    _ ≤ _ := Finset.card_le_card sub
    _ = _ := rfl

theorem length_le_N_blk {w : Nat} {gs : List (Nat × Nat × Nat)} (hwf : WF (2 * (w + 3)) gs)
    (c0 c1 : Bool) (L : List Nat) (hnd : L.Nodup) (hI : L.all (· < gs.length) = true)
    (hnt : L.all (resNontriv (2 * (w + 3)) (evalC (2 * (w + 3)) gs) (blkMask (2 * (w + 3)) c0 c1)) = true)
    (hds : pairOK (2 * (w + 3)) (evalC (2 * (w + 3)) gs) (blkMask (2 * (w + 3)) c0 c1) L = true) :
    L.length ≤ N ((SD (w + 3) gs).image (precomp (blk w c0 c1))) := by
  rw [← List.toFinset_card_of_nodup hnd]
  simp only [List.all_eq_true] at hI hnt
  exact card_le_N_blk hwf c0 c1 _ (fun i hi => by simpa using hI i (List.mem_toFinset.1 hi))
    (fun i hi => hnt i (List.mem_toFinset.1 hi))
    (fun i hi i' hi' => pairOK_spec hds i (List.mem_toFinset.1 hi) i' (List.mem_toFinset.1 hi'))


/-! ## Converse bridge: gates that are trivial on a tie cube are lost in the derivation. -/

theorem constOn_bits {M t : Nat} (h : constOn M t = true) :
    ∃ d : Bool, ∀ r, M.testBit r = true → t.testBit r = d := by
  unfold constOn at h
  rcases Bool.or_eq_true _ _ |>.mp h with h | h
  · refine ⟨false, fun r hr => ?_⟩
    have : (t &&& M).testBit r = false := by rw [beq_iff_eq.mp h]; simp
    rw [Nat.testBit_and, hr] at this; simpa using this
  · refine ⟨true, fun r hr => ?_⟩
    have : (t &&& M).testBit r = M.testBit r := by rw [beq_iff_eq.mp h]
    rw [Nat.testBit_and, hr] at this; simpa using this

theorem row_tie {w : ℕ} (c : Bool) (j : Fin (w + 2)) (z' : Fin (2 * (w + 1)) → Bool) :
    (tieMask (2 * (w + 2)) j c).testBit (rowOf (w + 2) (embIns (w + 1) c j z')) = true := by
  rw [tieMask_testBitC]
  have hj := j.isLt
  have h0 : (rowOf (w + 2) (embIns (w + 1) c j z')).testBit (2 * j) = c := by
    rw [testBit_rowOf]
    have := zb_pos (w + 2) (embIns (w + 1) c j z') 0 j
    simp only [Fin.val_zero, Nat.add_zero] at this
    rw [this, embIns_same]; simp
  have h1 : (rowOf (w + 2) (embIns (w + 1) c j z')).testBit (2 * j + 1) = c := by
    rw [testBit_rowOf]
    have := zb_pos (w + 2) (embIns (w + 1) c j z') 1 j
    simp only [Fin.val_one] at this
    rw [this, embIns_same]; simp; omega
  simp [rowOf_lt, h0, h1]

/-- Gate `i` is constant or `±` a surviving input on the rows `M` (level `j` tied). -/
def resTriv (n : Nat) (T : Array Nat) (M j i : Nat) : Bool :=
  constOn M T[n + i]! || (List.range n).any fun v => v / 2 != j && constOn M (T[n + i]! ^^^ T[v]!)

theorem triv_res {w : Nat} {gs : List (Nat × Nat × Nat)} (hwf : WF (2 * (w + 2)) gs) (c : Bool)
    (j : Fin (w + 2)) (i : Nat)
    (h : resTriv (2 * (w + 2)) (evalC (2 * (w + 2)) gs) (tieMask (2 * (w + 2)) j c) j i = true) :
    Triv (precomp (embIns (w + 1) c j) (nodeF (w + 2) gs (2 * (w + 2) + i))) := by
  simp only [resTriv, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, List.mem_range,
    bne_iff_ne, ne_eq] at h
  rcases h with h | ⟨v, hv, hne, h⟩
  · obtain ⟨d, hd⟩ := constOn_bits h
    exact Or.inl ⟨d, funext fun z' => by simp only [precomp]; rw [nodeF_table]; exact hd _ (row_tie c j z')⟩
  · obtain ⟨d, hd⟩ := constOn_bits h
    have hl : v / 2 < w + 2 := by omega
    have hm : v % 2 < 2 := Nat.mod_lt _ (by norm_num)
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (x := (⟨v / 2, hl⟩ : Fin (w + 2))) (y := j)
      (by intro e; apply hne; rw [← e])
    refine Or.inr ⟨pos ⟨v % 2, hm⟩ k, d, funext fun z' => ?_⟩
    simp only [precomp]
    have hb := hd _ (row_tie c j z')
    rw [Nat.testBit_xor, ← nodeF_table, ← nodeF_table, nodeF_input hwf hv] at hb
    have hz : zb (w + 2) (embIns (w + 1) c j z') v = z' (pos ⟨v % 2, hm⟩ k) := by
      have := zb_pos (w + 2) (embIns (w + 1) c j z') ⟨v % 2, hm⟩ (j.succAbove k)
      rw [hk] at this
      simp only at this
      rw [show 2 * (v / 2) + v % 2 = v by omega] at this
      rw [this, ← hk, embIns_succAbove]
    simp only at hb
    rw [hz] at hb
    rw [← hb]
    cases nodeF (w + 2) gs (2 * (w + 2) + i) (embIns (w + 1) c j z') <;>
      cases z' (pos ⟨v % 2, hm⟩ k) <;> rfl

theorem lost_ge {w : Nat} {gs : List (Nat × Nat × Nat)} (hwf : WF (2 * (w + 2)) gs) (c : Bool)
    (j : Fin (w + 2)) (L : List Nat) (hnd : L.Nodup) (hI : L.all (· < gs.length) = true)
    (ht : L.all (resTriv (2 * (w + 2)) (evalC (2 * (w + 2)) gs) (tieMask (2 * (w + 2)) j c) j) = true) :
    L.length ≤ ((Finset.range gs.length).filter
      (lostGate (embIns (w + 1) c j) (gD (w + 2) gs))).card := by
  rw [← List.toFinset_card_of_nodup hnd]
  apply Finset.card_le_card
  intro i hi
  have hi' := List.mem_toFinset.1 hi
  simp only [List.all_eq_true] at hI ht
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simpa using hI i hi'), Or.inl ?_⟩
  have hT := triv_res hwf c j i (ht i hi')
  rw [← norm_nodeF]
  rcases norm_cases (nodeF (w + 2) gs (2 * (w + 2) + i)) with h | h <;> rw [h]
  · exact hT
  · exact triv_not hT

theorem exact_aux {a b n K R L : ℕ} (hS : n ≤ L) (k : R ≤ a) (l : K ≤ b) (e : a + b = n)
    (hRK : R + K = L) : a + K = n := by omega

theorem fin_aux {n x R L : ℕ} (hn : n ≤ L) (hx : R ≤ x) (h : x + 12 ≤ n) (hlt : L < R + 12) : False := by
  omega

/-! ## Generic exact counts from one Boolean table check -/

def chkBlk (n : Nat) (T : Array Nat) (len M : Nat) (R : List Nat) : Bool :=
  decide R.Nodup && R.all (· < len) && R.all (resNontriv n T M) && pairOK n T M R

def chkTie (n : Nat) (T : Array Nat) (len M j : Nat) (R K : List Nat) : Bool :=
  chkBlk n T len M R && decide K.Nodup && K.all (· < len) && K.all (resTriv n T M j) &&
    (R.length + K.length == len)

theorem tie_exact {w : Nat} {gs : List (Nat × Nat × Nat)} (hred : redChk (2 * (w + 2)) gs = true)
    {T : Array Nat} (hT : evalC (2 * (w + 2)) gs = T) (c : Bool) (j : Fin (w + 2)) (R K : List Nat)
    (h : chkTie (2 * (w + 2)) T gs.length (tieMask (2 * (w + 2)) j c) j R K = true) :
    N ((SD (w + 2) gs).image (precomp (embIns (w + 1) c j))) + K.length = N (SD (w + 2) gs) ∧
      N (SD (w + 2) gs) ≤ gs.length := by
  subst hT
  simp only [chkTie, chkBlk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  have hwf := (red_facts hred).1
  have hS := N_SD_le (w + 2) gs
  have k := length_le_N_resC hwf c j R h1 h2 h3 h4
  have l := lost_ge hwf c j K h5 h6 h7
  have e := der_exact_loss (embIns (w + 1) c j) (embIns_atom (w + 1) c j) (der_of_red hred)
  exact ⟨exact_aux hS k l e h8, hS⟩

/-- Top tie of a width `w + 3` circuit, in the form used by `TopSeq`. -/
theorem top_exact {w : Nat} {gs : List (Nat × Nat × Nat)} (hred : redChk (2 * (w + 3)) gs = true)
    {T : Array Nat} (hT : evalC (2 * (w + 3)) gs = T) (c : Bool) (R K : List Nat)
    (h : chkTie (2 * (w + 3)) T gs.length (tieMask (2 * (w + 3)) 0 c) 0 R K = true) :
    N ((SD (w + 3) gs).image (precomp (embIns (w + 2) c 0))) + K.length = N (SD (w + 3) gs) ∧
      N (SD (w + 3) gs) ≤ gs.length :=
  tie_exact (w := w + 1) hred hT c 0 R K h

/-- Level-1 tie of a width `w + 3` circuit, in the form used by `MidSeq`. -/
theorem mid_exact {w : Nat} {gs : List (Nat × Nat × Nat)} (hred : redChk (2 * (w + 3)) gs = true)
    {T : Array Nat} (hT : evalC (2 * (w + 3)) gs = T) (c : Bool) (R K : List Nat)
    (h : chkTie (2 * (w + 3)) T gs.length (tieMask (2 * (w + 3)) 1 c) 1 R K = true) :
    N ((SD (w + 3) gs).image (precomp (embIns (w + 2) c 1))) + K.length = N (SD (w + 3) gs) ∧
      N (SD (w + 3) gs) ≤ gs.length :=
  tie_exact (w := w + 1) hred hT c 1 R K h

theorem blk_ge {w : Nat} {gs : List (Nat × Nat × Nat)} (hred : redChk (2 * (w + 3)) gs = true)
    {T : Array Nat} (hT : evalC (2 * (w + 3)) gs = T) (c0 c1 : Bool) (R : List Nat)
    (h : chkBlk (2 * (w + 3)) T gs.length (blkMask (2 * (w + 3)) c0 c1) R = true) :
    R.length ≤ N ((SD (w + 3) gs).image (precomp (blk w c0 c1))) := by
  subst hT
  simp only [chkBlk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact length_le_N_blk (red_facts hred).1 c0 c1 R h1 h2 h3 h4

/-- A circuit whose level-1 tie at `c1` loses exactly `K.length` and whose block ties at `c1` all
keep `RB.length > gs.length - 12` classes refutes `MidSeq K.length`. -/
theorem midSeq_refute {w : Nat} {gs : List (Nat × Nat × Nat)} (hred : redChk (2 * (w + 3)) gs = true)
    (hW : ∀ p, IsWire (SD (w + 3) gs) (fun z => sort2 (w + 3) z p))
    {T : Array Nat} (hT : evalC (2 * (w + 3)) gs = T) (c1 : Bool) (R K RB : List Nat)
    (h1 : chkTie (2 * (w + 3)) T gs.length (tieMask (2 * (w + 3)) 1 c1) 1 R K = true)
    (hB : ∀ c0, chkBlk (2 * (w + 3)) T gs.length (blkMask (2 * (w + 3)) c0 c1) RB = true)
    (hlt : gs.length < RB.length + 12) : ¬ MidSeq K.length := by
  intro H
  obtain ⟨e, hS⟩ := mid_exact hred hT c1 R K h1
  obtain ⟨c0, h⟩ := H w (SD (w + 3) gs) (sl_SD (red_facts hred).1) hW c1 e
  exact fin_aux hS (blk_ge hred hT c0 c1 RB (hB c0)) h hlt

theorem midSeqMax_refute {w : Nat} {gs : List (Nat × Nat × Nat)} (hred : redChk (2 * (w + 3)) gs = true)
    (hW : ∀ p, IsWire (SD (w + 3) gs) (fun z => sort2 (w + 3) z p))
    {T : Array Nat} (hT : evalC (2 * (w + 3)) gs = T) (c1 : Bool) (R K R' K' RB : List Nat)
    (h1 : chkTie (2 * (w + 3)) T gs.length (tieMask (2 * (w + 3)) 1 c1) 1 R K = true)
    (h1' : chkTie (2 * (w + 3)) T gs.length (tieMask (2 * (w + 3)) 1 (!c1)) 1 R' K' = true)
    (hK : K'.length = K.length)
    (hB : ∀ c0, chkBlk (2 * (w + 3)) T gs.length (blkMask (2 * (w + 3)) c0 c1) RB = true)
    (hlt : gs.length < RB.length + 12) : ¬ MidSeqMax K.length := by
  intro H
  obtain ⟨e, hS⟩ := mid_exact hred hT c1 R K h1
  obtain ⟨e', _⟩ := mid_exact hred hT (!c1) R' K' h1'
  rw [hK] at e'
  obtain ⟨c0, h⟩ := H w (SD (w + 3) gs) (sl_SD (red_facts hred).1) hW c1 e e'.ge
  exact fin_aux hS (blk_ge hred hT c0 c1 RB (hB c0)) h hlt

theorem topSeq_refute {w : Nat} {gs : List (Nat × Nat × Nat)} (hred : redChk (2 * (w + 3)) gs = true)
    (hW : ∀ p, IsWire (SD (w + 3) gs) (fun z => sort2 (w + 3) z p))
    {T : Array Nat} (hT : evalC (2 * (w + 3)) gs = T) (c0 : Bool) (R K RB : List Nat)
    (h0 : chkTie (2 * (w + 3)) T gs.length (tieMask (2 * (w + 3)) 0 c0) 0 R K = true)
    (hB : ∀ c1, chkBlk (2 * (w + 3)) T gs.length (blkMask (2 * (w + 3)) c0 c1) RB = true)
    (hlt : gs.length < RB.length + 12) : ¬ TopSeq K.length := by
  intro H
  obtain ⟨e, hS⟩ := top_exact hred hT c0 R K h0
  obtain ⟨c1, h⟩ := H w (SD (w + 3) gs) (sl_SD (red_facts hred).1) hW c0 e
  exact fin_aux hS (blk_ge hred hT c0 c1 RB (hB c1)) h hlt

theorem topBlock2_refute {w : Nat} {gs : List (Nat × Nat × Nat)} (hred : redChk (2 * (w + 3)) gs = true)
    (hW : ∀ p, IsWire (SD (w + 3) gs) (fun z => sort2 (w + 3) z p))
    {T : Array Nat} (hT : evalC (2 * (w + 3)) gs = T) (RB : List Nat)
    (hB : ∀ c0 c1, chkBlk (2 * (w + 3)) T gs.length (blkMask (2 * (w + 3)) c0 c1) RB = true)
    (hlt : gs.length < RB.length + 12) : ¬ TopBlock2 := by
  intro H
  obtain ⟨c0, c1, h⟩ := H w (SD (w + 3) gs) (sl_SD (red_facts hred).1) hW
  exact fin_aux (N_SD_le (w + 3) gs) (blk_ge hred hT c0 c1 RB (hB c0 c1)) h hlt

def blockTen4 : List (Nat × Nat × Nat) :=
  [(0, 1, 8), (0, 1, 14), (0, 7, 6), (1, 7, 6), (2, 3, 6), (4, 5, 6), (6, 7, 6), (2, 6, 6), (3, 6, 6), (4, 6, 6), (17, 16, 4), (16, 17, 4), (18, 13, 8), (16, 13, 4), (15, 21, 4), (22, 19, 4), (20, 23, 14), (14, 24, 14), (14, 24, 7), (25, 11, 4), (11, 25, 4), (27, 26, 8), (11, 26, 4), (10, 30, 4), (31, 28, 4), (29, 32, 14), (33, 7, 6), (12, 34, 8), (2, 35, 6), (3, 35, 6), (13, 34, 8), (4, 38, 6), (5, 38, 6), (14, 34, 8), (6, 41, 6), (7, 41, 6)]

def b10T : Array Nat := #[77194726158210796949047323339125271902179989777093709359638389338608753093290, 92633671389852956338856788006950326282615987732512451231566067206330503711948, 108980789870415242751596221184647442685430573802955824978313020242741769072880, 115341536360906404779899502576747487978354537254490211650198994186870666100480, 115790322417210952336529717160220497262186272106556906860092653394915770695680, 115792089210356248762697446947946071893095522863849111501270640965525260206080, 115792089237316195417293883273301227089774477609353836086800156426807153786880, 115792089237316195423570985008687907852929702298719625575994209400481361428480, 61755780926568637559237858671300217521743991821674967487710711470887002474632, 108072616621495115728666252674775380663051985687931193103493745074052254330606, 38597363079105398474523661669562635951203422344187167500973652871781632617130, 23158417847463239084714197001737581570858166353280675885969541566041686854860, 7208846022556650298743718911046717998647158578405638228137437136679416631280, 1766847064367008190348776961485993528642204633542619499225931411217121280, 6277101735386680763835789423207666416083908700390324961280, 6811299366900952677513383002322830547394270029996557842901117513206045143280, 450552876409790649899735126584791838695036124586599968743586059104813121280, 1766820105243093318178024834441792323898330994954864297175246224087777280, 1759945318841362991506052953380635529638665912296406487913057221582192640, 450546001623388919573063154703730681900776459503941510934323870102307536640, 1759945318431593765795862750567331516005513703443987907049882410188472320, 450546001518489610957265193025887755398603816993301684448046385835918032640, 6784796660929276812528324632086441189075262332259166839453699975082509598960, 6784796660923106170438280314767762443965377833469341357641551906779100610800, 6786453080046335905747264656175043441251948926748090162589782385355711774960, 6786453080046335912001378606312498356084604326777577266004241139321647595760, 115792089237316195423547997223438682004266850642462384726788134061488740499455, 5429162464037068729601102885049998684663514041269498734736395660424935309360, 21801127231453971902313921280475081899437076067772597354701696087144974568460, 5429162464037068729582712656850618005472972978613527756380614320544619364400, 4597557049845169812592960522208334313668606544073195520, 38597363079105398474522129150546020894593906399174621402078083950818410277546, 31330320668620741173750822057054326928114881043250422283839284138024895128226, 34949762311312120326805963828288072265075507110740997387394447170190953882290, 80842326926004075096765021180399835588329343681022859658097766059818587202226, 1215609329293866520964627110490230878203246348515460563960430575989078098608, 109574459542861084540904527447910113579436810391765701067689044477527132795456, 114747866688460562990591196313484817084348300665680335560822969952085302377904, 239477068812887040614829206070014976025184717535716544009090741061746688, 115790561856634734713454440757985518610088973789739340429721452884703402262528, 115791849770932466385772723350181050545192821180666677931641841475737628639232, 850739569201092944760222778714014577586923944736454606848, 115792089237316195418144622842502320034059551895023619194894076739803513094144, 115792089237316195422720245439486814908644628013049842467900289087485002121216]

def b10Rep0 : List Nat := [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]
def b10Rep1 : List Nat := [0, 1, 2, 3, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 30, 31, 32, 33, 34, 35]
def b10RepB : List Nat := [5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 30, 31, 32, 33, 34, 35]
def b10Lost0 : List Nat := [0, 1, 2, 3]
def b10Lost1 : List Nat := [4, 7, 8, 27, 28, 29]

set_option maxHeartbeats 400000000 in
theorem b10_red : redChk (2 * (1 + 3)) blockTen4 = true := by decide +kernel

set_option maxHeartbeats 400000000 in
theorem b10_T : evalC (2 * (1 + 3)) blockTen4 = b10T := by decide +kernel

theorem b10_len : blockTen4.length = 36 := by decide +kernel

/-- top tie, either value: `b10Rep0` (32 gates) survive as distinct classes, `b10Lost0` (4) are trivial -/
theorem b10_chk0 : ∀ c : Bool, chkTie (2 * (1 + 3)) b10T blockTen4.length
    (tieMask (2 * (1 + 3)) 0 c) 0 b10Rep0 b10Lost0 = true := by decide +kernel

/-- level-1 tie, either value: `b10Rep1` (30) survive, `b10Lost1` (6) are trivial -/
theorem b10_chk1 : ∀ c : Bool, chkTie (2 * (1 + 3)) b10T blockTen4.length
    (tieMask (2 * (1 + 3)) 1 c) 1 b10Rep1 b10Lost1 = true := by decide +kernel

/-- every top block tie: `b10RepB` (26) survive as distinct classes -/
theorem b10_chkB : ∀ c0 c1 : Bool, chkBlk (2 * (1 + 3)) b10T blockTen4.length
    (blkMask (2 * (1 + 3)) c0 c1) b10RepB = true := by decide +kernel

set_option maxHeartbeats 400000000 in
theorem b10_tabs :
    (evalC 8 blockTen4)[8 + 0]! = 61755780926568637559237858671300217521743991821674967487710711470887002474632 ∧
    (evalC 8 blockTen4)[8 + 28]! = 109574459542861084540904527447910113579436810391765701067689044477527132795456 ∧
    (evalC 8 blockTen4)[8 + 31]! = 115790561856634734713454440757985518610088973789739340429721452884703402262528 ∧
    (evalC 8 blockTen4)[8 + 34]! = 115792089237316195418144622842502320034059551895023619194894076739803513094144 ∧
    (evalC 8 blockTen4)[8 + 1]! = 108072616621495115728666252674775380663051985687931193103493745074052254330606 ∧
    (evalC 8 blockTen4)[8 + 29]! = 114747866688460562990591196313484817084348300665680335560822969952085302377904 ∧
    (evalC 8 blockTen4)[8 + 32]! = 115791849770932466385772723350181050545192821180666677931641841475737628639232 ∧
    (evalC 8 blockTen4)[8 + 35]! = 115792089237316195422720245439486814908644628013049842467900289087485002121216 := by decide +kernel

set_option maxHeartbeats 400000000 in
theorem b10_sorts : ∀ r, r < 256 →
    sort2 4 (zOf 4 r) (pos 0 0) = Nat.testBit 61755780926568637559237858671300217521743991821674967487710711470887002474632 r ∧
    sort2 4 (zOf 4 r) (pos 0 1) = Nat.testBit 109574459542861084540904527447910113579436810391765701067689044477527132795456 r ∧
    sort2 4 (zOf 4 r) (pos 0 2) = Nat.testBit 115790561856634734713454440757985518610088973789739340429721452884703402262528 r ∧
    sort2 4 (zOf 4 r) (pos 0 3) = Nat.testBit 115792089237316195418144622842502320034059551895023619194894076739803513094144 r ∧
    sort2 4 (zOf 4 r) (pos 1 0) = Nat.testBit 108072616621495115728666252674775380663051985687931193103493745074052254330606 r ∧
    sort2 4 (zOf 4 r) (pos 1 1) = Nat.testBit 114747866688460562990591196313484817084348300665680335560822969952085302377904 r ∧
    sort2 4 (zOf 4 r) (pos 1 2) = Nat.testBit 115791849770932466385772723350181050545192821180666677931641841475737628639232 r ∧
    sort2 4 (zOf 4 r) (pos 1 3) = Nat.testBit 115792089237316195422720245439486814908644628013049842467900289087485002121216 r := by decide +kernel

theorem b10_wire {i N : Nat} {p : Fin 8} (hi : i < 36) (ht : (evalC 8 blockTen4)[8 + i]! = N)
    (hs : ∀ r, r < 256 → sort2 4 (zOf 4 r) p = Nat.testBit N r) :
    IsWire (SD 4 blockTen4) (fun z => sort2 4 z p) := by
  refine Or.inr ?_
  have e : (fun z => sort2 4 z p) = nodeF 4 blockTen4 (2 * 4 + i) := by
    funext z
    rw [nodeF_table, show 2 * 4 = 8 from rfl, ht]
    have := hs (rowOf 4 z) (rowOf_lt 4 z)
    rwa [zOf_rowOf] at this
  rw [e]
  simp only [SD, List.mem_toFinset, List.mem_map, List.mem_range]
  exact ⟨i, by rw [b10_len]; exact hi, rfl⟩

theorem b10_wires : ∀ p, IsWire (SD 4 blockTen4) (fun z => sort2 4 z p) := by
  intro p
  obtain ⟨k, l, rfl⟩ := pos_surjective p
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := b10_tabs
  fin_cases k <;> fin_cases l
  · exact b10_wire (by norm_num) t0 fun r hr => (b10_sorts r hr).1
  · exact b10_wire (by norm_num) t1 fun r hr => (b10_sorts r hr).2.1
  · exact b10_wire (by norm_num) t2 fun r hr => (b10_sorts r hr).2.2.1
  · exact b10_wire (by norm_num) t3 fun r hr => (b10_sorts r hr).2.2.2.1
  · exact b10_wire (by norm_num) t4 fun r hr => (b10_sorts r hr).2.2.2.2.1
  · exact b10_wire (by norm_num) t5 fun r hr => (b10_sorts r hr).2.2.2.2.2.1
  · exact b10_wire (by norm_num) t6 fun r hr => (b10_sorts r hr).2.2.2.2.2.2.1
  · exact b10_wire (by norm_num) t7 fun r hr => (b10_sorts r hr).2.2.2.2.2.2.2

def blockTen4p : List (Nat × Nat × Nat) :=
  [(0, 1, 8), (0, 1, 14), (0, 7, 6), (1, 7, 6), (2, 3, 6), (4, 5, 6), (6, 7, 6), (2, 6, 6), (3, 6, 6), (4, 6, 6), (17, 16, 4), (16, 17, 4), (18, 13, 8), (16, 13, 4), (15, 21, 4), (22, 19, 4), (20, 23, 14), (14, 24, 14), (14, 24, 7), (25, 11, 4), (11, 25, 4), (27, 26, 8), (11, 26, 4), (10, 30, 4), (31, 28, 4), (29, 32, 14), (33, 7, 6), (12, 34, 8), (2, 35, 6), (3, 35, 6), (13, 34, 8), (4, 38, 6), (5, 38, 6), (14, 34, 8), (6, 41, 6), (7, 41, 6), (2, 4, 6)]

def b10pT : Array Nat := #[77194726158210796949047323339125271902179989777093709359638389338608753093290, 92633671389852956338856788006950326282615987732512451231566067206330503711948, 108980789870415242751596221184647442685430573802955824978313020242741769072880, 115341536360906404779899502576747487978354537254490211650198994186870666100480, 115790322417210952336529717160220497262186272106556906860092653394915770695680, 115792089210356248762697446947946071893095522863849111501270640965525260206080, 115792089237316195417293883273301227089774477609353836086800156426807153786880, 115792089237316195423570985008687907852929702298719625575994209400481361428480, 61755780926568637559237858671300217521743991821674967487710711470887002474632, 108072616621495115728666252674775380663051985687931193103493745074052254330606, 38597363079105398474523661669562635951203422344187167500973652871781632617130, 23158417847463239084714197001737581570858166353280675885969541566041686854860, 7208846022556650298743718911046717998647158578405638228137437136679416631280, 1766847064367008190348776961485993528642204633542619499225931411217121280, 6277101735386680763835789423207666416083908700390324961280, 6811299366900952677513383002322830547394270029996557842901117513206045143280, 450552876409790649899735126584791838695036124586599968743586059104813121280, 1766820105243093318178024834441792323898330994954864297175246224087777280, 1759945318841362991506052953380635529638665912296406487913057221582192640, 450546001623388919573063154703730681900776459503941510934323870102307536640, 1759945318431593765795862750567331516005513703443987907049882410188472320, 450546001518489610957265193025887755398603816993301684448046385835918032640, 6784796660929276812528324632086441189075262332259166839453699975082509598960, 6784796660923106170438280314767762443965377833469341357641551906779100610800, 6786453080046335905747264656175043441251948926748090162589782385355711774960, 6786453080046335912001378606312498356084604326777577266004241139321647595760, 115792089237316195423547997223438682004266850642462384726788134061488740499455, 5429162464037068729601102885049998684663514041269498734736395660424935309360, 21801127231453971902313921280475081899437076067772597354701696087144974568460, 5429162464037068729582712656850618005472972978613527756380614320544619364400, 4597557049845169812592960522208334313668606544073195520, 38597363079105398474522129150546020894593906399174621402078083950818410277546, 31330320668620741173750822057054326928114881043250422283839284138024895128226, 34949762311312120326805963828288072265075507110740997387394447170190953882290, 80842326926004075096765021180399835588329343681022859658097766059818587202226, 1215609329293866520964627110490230878203246348515460563960430575989078098608, 109574459542861084540904527447910113579436810391765701067689044477527132795456, 114747866688460562990591196313484817084348300665680335560822969952085302377904, 239477068812887040614829206070014976025184717535716544009090741061746688, 115790561856634734713454440757985518610088973789739340429721452884703402262528, 115791849770932466385772723350181050545192821180666677931641841475737628639232, 850739569201092944760222778714014577586923944736454606848, 115792089237316195418144622842502320034059551895023619194894076739803513094144, 115792089237316195422720245439486814908644628013049842467900289087485002121216, 6812858325817343631128823690335239218795627826582083631172443717816089047280]

def b10pRep0 : List Nat := [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]
def b10pRep1 : List Nat := [0, 1, 2, 3, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 30, 31, 32, 33, 34, 35]
def b10pRepB : List Nat := [5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 30, 31, 32, 33, 34, 35]
def b10pLost0 : List Nat := [0, 1, 2, 3]
def b10pLost1 : List Nat := [4, 7, 8, 27, 28, 29, 36]

set_option maxHeartbeats 400000000 in
theorem b10p_red : redChk (2 * (1 + 3)) blockTen4p = true := by decide +kernel

set_option maxHeartbeats 400000000 in
theorem b10p_T : evalC (2 * (1 + 3)) blockTen4p = b10pT := by decide +kernel

theorem b10p_len : blockTen4p.length = 37 := by decide +kernel

/-- top tie, either value: `b10pRep0` (33 gates) survive as distinct classes, `b10pLost0` (4) are trivial -/
theorem b10p_chk0 : ∀ c : Bool, chkTie (2 * (1 + 3)) b10pT blockTen4p.length
    (tieMask (2 * (1 + 3)) 0 c) 0 b10pRep0 b10pLost0 = true := by decide +kernel

/-- level-1 tie, either value: `b10pRep1` (30) survive, `b10pLost1` (7) are trivial -/
theorem b10p_chk1 : ∀ c : Bool, chkTie (2 * (1 + 3)) b10pT blockTen4p.length
    (tieMask (2 * (1 + 3)) 1 c) 1 b10pRep1 b10pLost1 = true := by decide +kernel

/-- every top block tie: `b10pRepB` (26) survive as distinct classes -/
theorem b10p_chkB : ∀ c0 c1 : Bool, chkBlk (2 * (1 + 3)) b10pT blockTen4p.length
    (blkMask (2 * (1 + 3)) c0 c1) b10pRepB = true := by decide +kernel

set_option maxHeartbeats 400000000 in
theorem b10p_tabs :
    (evalC 8 blockTen4p)[8 + 0]! = 61755780926568637559237858671300217521743991821674967487710711470887002474632 ∧
    (evalC 8 blockTen4p)[8 + 28]! = 109574459542861084540904527447910113579436810391765701067689044477527132795456 ∧
    (evalC 8 blockTen4p)[8 + 31]! = 115790561856634734713454440757985518610088973789739340429721452884703402262528 ∧
    (evalC 8 blockTen4p)[8 + 34]! = 115792089237316195418144622842502320034059551895023619194894076739803513094144 ∧
    (evalC 8 blockTen4p)[8 + 1]! = 108072616621495115728666252674775380663051985687931193103493745074052254330606 ∧
    (evalC 8 blockTen4p)[8 + 29]! = 114747866688460562990591196313484817084348300665680335560822969952085302377904 ∧
    (evalC 8 blockTen4p)[8 + 32]! = 115791849770932466385772723350181050545192821180666677931641841475737628639232 ∧
    (evalC 8 blockTen4p)[8 + 35]! = 115792089237316195422720245439486814908644628013049842467900289087485002121216 := by decide +kernel

set_option maxHeartbeats 400000000 in
theorem b10p_sorts : ∀ r, r < 256 →
    sort2 4 (zOf 4 r) (pos 0 0) = Nat.testBit 61755780926568637559237858671300217521743991821674967487710711470887002474632 r ∧
    sort2 4 (zOf 4 r) (pos 0 1) = Nat.testBit 109574459542861084540904527447910113579436810391765701067689044477527132795456 r ∧
    sort2 4 (zOf 4 r) (pos 0 2) = Nat.testBit 115790561856634734713454440757985518610088973789739340429721452884703402262528 r ∧
    sort2 4 (zOf 4 r) (pos 0 3) = Nat.testBit 115792089237316195418144622842502320034059551895023619194894076739803513094144 r ∧
    sort2 4 (zOf 4 r) (pos 1 0) = Nat.testBit 108072616621495115728666252674775380663051985687931193103493745074052254330606 r ∧
    sort2 4 (zOf 4 r) (pos 1 1) = Nat.testBit 114747866688460562990591196313484817084348300665680335560822969952085302377904 r ∧
    sort2 4 (zOf 4 r) (pos 1 2) = Nat.testBit 115791849770932466385772723350181050545192821180666677931641841475737628639232 r ∧
    sort2 4 (zOf 4 r) (pos 1 3) = Nat.testBit 115792089237316195422720245439486814908644628013049842467900289087485002121216 r := by decide +kernel

theorem b10p_wire {i N : Nat} {p : Fin 8} (hi : i < 37) (ht : (evalC 8 blockTen4p)[8 + i]! = N)
    (hs : ∀ r, r < 256 → sort2 4 (zOf 4 r) p = Nat.testBit N r) :
    IsWire (SD 4 blockTen4p) (fun z => sort2 4 z p) := by
  refine Or.inr ?_
  have e : (fun z => sort2 4 z p) = nodeF 4 blockTen4p (2 * 4 + i) := by
    funext z
    rw [nodeF_table, show 2 * 4 = 8 from rfl, ht]
    have := hs (rowOf 4 z) (rowOf_lt 4 z)
    rwa [zOf_rowOf] at this
  rw [e]
  simp only [SD, List.mem_toFinset, List.mem_map, List.mem_range]
  exact ⟨i, by rw [b10p_len]; exact hi, rfl⟩

theorem b10p_wires : ∀ p, IsWire (SD 4 blockTen4p) (fun z => sort2 4 z p) := by
  intro p
  obtain ⟨k, l, rfl⟩ := pos_surjective p
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := b10p_tabs
  fin_cases k <;> fin_cases l
  · exact b10p_wire (by norm_num) t0 fun r hr => (b10p_sorts r hr).1
  · exact b10p_wire (by norm_num) t1 fun r hr => (b10p_sorts r hr).2.1
  · exact b10p_wire (by norm_num) t2 fun r hr => (b10p_sorts r hr).2.2.1
  · exact b10p_wire (by norm_num) t3 fun r hr => (b10p_sorts r hr).2.2.2.1
  · exact b10p_wire (by norm_num) t4 fun r hr => (b10p_sorts r hr).2.2.2.2.1
  · exact b10p_wire (by norm_num) t5 fun r hr => (b10p_sorts r hr).2.2.2.2.2.1
  · exact b10p_wire (by norm_num) t6 fun r hr => (b10p_sorts r hr).2.2.2.2.2.2.1
  · exact b10p_wire (by norm_num) t7 fun r hr => (b10p_sorts r hr).2.2.2.2.2.2.2

/-- **`TopBlock2` is false.** -/
theorem not_topBlock2 : ¬ TopBlock2 :=
  topBlock2_refute (w := 1) b10_red b10_wires b10_T b10RepB b10_chkB (by decide)

/-- **`MidSeq 7` is false**: level-1 tie loses exactly 7, the residual's top tie only 4 at both values. -/
theorem not_midSeq7 : ¬ MidSeq 7 :=
  midSeq_refute (w := 1) b10p_red b10p_wires b10p_T false b10pRep1 b10pLost1 b10pRepB
    (b10p_chk1 false) (fun c0 => b10p_chkB c0 false) (by decide)

/-- **`MidSeqMax 7` is false.** -/
theorem not_midSeqMax7 : ¬ MidSeqMax 7 :=
  midSeqMax_refute (w := 1) b10p_red b10p_wires b10p_T false b10pRep1 b10pLost1 b10pRep1 b10pLost1
    b10pRepB (b10p_chk1 false) (b10p_chk1 true) rfl (fun c0 => b10p_chkB c0 false) (by decide)

/-- **`MidSeq 6` is false.** -/
theorem not_midSeq6 : ¬ MidSeq 6 :=
  midSeq_refute (w := 1) b10_red b10_wires b10_T false b10Rep1 b10Lost1 b10RepB
    (b10_chk1 false) (fun c0 => b10_chkB c0 false) (by decide)

/-- **`MidSeqMax 6` is false.** -/
theorem not_midSeqMax6 : ¬ MidSeqMax 6 :=
  midSeqMax_refute (w := 1) b10_red b10_wires b10_T false b10Rep1 b10Lost1 b10Rep1 b10Lost1
    b10RepB (b10_chk1 false) (b10_chk1 true) rfl (fun c0 => b10_chkB c0 false) (by decide)

/-- **`TopSeq 4` is false.** -/
theorem not_topSeq4 : ¬ TopSeq 4 :=
  topSeq_refute (w := 1) b10_red b10_wires b10_T false b10Rep0 b10Lost0 b10RepB
    (b10_chk0 false) (fun c1 => b10_chkB false c1) (by decide)

/-- Exact numbers for `blockTen4` (S = its family): top tie loses exactly 4, level-1 tie exactly 6,
every top block tie keeps at least 26 of at most 36 classes. -/
theorem b10_numbers (c0 c1 : Bool) :
    N ((SD (1 + 3) blockTen4).image (precomp (embIns (1 + 2) c0 0))) + b10Lost0.length = N (SD (1 + 3) blockTen4) ∧
    N ((SD (1 + 3) blockTen4).image (precomp (embIns (1 + 2) c1 1))) + b10Lost1.length = N (SD (1 + 3) blockTen4) ∧
    b10RepB.length ≤ N ((SD (1 + 3) blockTen4).image (precomp (blk 1 c0 c1))) ∧
    N (SD (1 + 3) blockTen4) ≤ blockTen4.length ∧
    b10Lost0.length = 4 ∧ b10Lost1.length = 6 ∧ b10RepB.length = 26 ∧ blockTen4.length = 36 :=
  ⟨(top_exact (w := 1) b10_red b10_T c0 _ _ (b10_chk0 c0)).1,
   (mid_exact (w := 1) b10_red b10_T c1 _ _ (b10_chk1 c1)).1,
   blk_ge (w := 1) b10_red b10_T c0 c1 _ (b10_chkB c0 c1),
   (top_exact (w := 1) b10_red b10_T c0 _ _ (b10_chk0 c0)).2, rfl, rfl, rfl, b10_len⟩

end SortVsCheck.CircTest
