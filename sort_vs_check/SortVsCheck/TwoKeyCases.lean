module

public import SortVsCheck.TwoKeyTopThree

/-!
# Case analysis for the top-pair tie, gate by gate (derivation level)

Under the tie `a_top = b_top = 0` (`embAt w 0`) a gate is `LocalDegen` if it reads `a_top` or
`b_top` directly (`Reads`), or reads a gate whose restriction is constant. A gate whose two
inputs are both literals of the pair (`BothReader`) restricts to a constant.

* `first_nonsym_reads`: the first gate not symmetric in `(a_top, b_top)` is a reader (every
  derivation; extracted from `top_three_degenerate`).
* `caseA_three`: two distinct symmetric both-readers (e.g. `a∧b`, `a∨b` computed directly)
  give three `LocalDegen` gates.
* `caseA_succ`: each successor of a both-reader that is not the first non-symmetric gate adds one.
* `caseA1_four`: if the first non-symmetric gate is itself a both-reader with a successor, four.
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical
open Theta

variable {w k : ℕ} {S : Finset (BF (2 * (w + 2)))} {g U V : ℕ → BF (2 * (w + 2))}
  {op : ℕ → Bool → Bool → Bool}

/-- Gate `i` reads `a_j` or `b_j` (possibly negated) directly. -/
def Reads (j : Fin (w + 2)) (U V : ℕ → BF (2 * (w + 2))) (i : ℕ) : Prop :=
  ∃ (r : Fin 2) (b : Bool), U i = (fun z => xor b (z (pos r j))) ∨ V i = (fun z => xor b (z (pos r j)))

/-- Both inputs of gate `i` are literals of pair `j`. -/
def BothReader (j : Fin (w + 2)) (U V : ℕ → BF (2 * (w + 2))) (i : ℕ) : Prop :=
  ∃ (r s : Fin 2) (b d : Bool), U i = (fun z => xor b (z (pos r j))) ∧
    V i = (fun z => xor d (z (pos s j)))

/-- Gate `s` reads gate `l`. -/
def Succ (U V : ℕ → BF (2 * (w + 2))) (g : ℕ → BF (2 * (w + 2))) (l s : ℕ) : Prop :=
  U s = g l ∨ V s = g l

theorem BothReader.reads {j : Fin (w + 2)} {i : ℕ} (h : BothReader j U V i) : Reads j U V i := by
  obtain ⟨r, -, b, -, hU, -⟩ := h; exact ⟨r, b, Or.inl hU⟩

theorem localDegen_of_reads {j : Fin (w + 2)} {i : ℕ} (h : Reads j U V i) :
    LocalDegen j g U V i := Or.inl h

theorem bothReader_const {j : Fin (w + 2)} {i : ℕ} (hg : g i = fun z => op i (U i z) (V i z))
    (h : BothReader j U V i) : ∃ c, precomp (embAt w j) (g i) = fun _ => c := by
  obtain ⟨r, s, b, d, hU, hV⟩ := h
  exact ⟨op i (xor b false) (xor d false), by funext y; simp [precomp, hg, hU, hV, embAt]⟩

theorem lit_triv {j : Fin (w + 2)} (r : Fin 2) (b : Bool) :
    Triv (fun z : Fin (2 * (w + 2)) → Bool => xor b (z (pos r j))) := Or.inr ⟨_, b, rfl⟩

/-- A successor comes later. -/
theorem Succ.lt (D : Der S k g op U V) {l s : ℕ} (hs : s < k) (hl : l < k) (h : Succ U V g l s) :
    l < s := by
  rcases h with h | h
  · rcases D.wU s hs with hT | ⟨l', hl', e⟩
    · exact absurd (h ▸ hT) (D.nt l hl)
    · rw [D.inj l hl l' (by omega) (h.symm.trans e)]; exact hl'
  · rcases D.wV s hs with hT | ⟨l', hl', e⟩
    · exact absurd (h ▸ hT) (D.nt l hl)
    · rw [D.inj l hl l' (by omega) (h.symm.trans e)]; exact hl'

/-- A gate with literal inputs reads no gate. -/
theorem Succ.not_bothReader (D : Der S k g op U V) {j : Fin (w + 2)} {l s : ℕ} (hl : l < k)
    (h : Succ U V g l s) (hb : BothReader j U V s) : False := by
  obtain ⟨r, r', b, d, hU, hV⟩ := hb
  rcases h with h | h
  · exact D.nt l hl (h ▸ hU ▸ lit_triv r b)
  · exact D.nt l hl (h ▸ hV ▸ lit_triv r' d)

theorem localDegen_of_succ_both (D : Der S k g op U V) {j : Fin (w + 2)} {l s : ℕ} (hs : s < k)
    (hl : l < k) (hb : BothReader j U V l) (h : Succ U V g l s) : LocalDegen j g U V s :=
  Or.inr (Or.inl ⟨l, h.lt D hs hl, h, bothReader_const (D.gate l hl) hb⟩)

/-- **Every derivation:** the first gate that is not symmetric in `(a_top, b_top)` reads `a_top`
or `b_top` directly, and every earlier gate is symmetric. -/
theorem first_nonsym_reads (D : Der S k g op U V)
    (hW : ∀ p, IsWire S (fun z => sort2 (w + 2) z p)) :
    ∃ i0 < k, ¬Sym2 (pos 0 0) (pos 1 0) (g i0) ∧ Reads 0 U V i0 ∧
      ∀ l < i0, Sym2 (pos 0 0) (pos 1 0) (g l) := by
  obtain ⟨-, -, hoS⟩ := top_data hW
  have hex : ∃ i, i < k ∧ ¬Sym2 (pos 0 0) (pos 1 0) (g i) := by
    obtain ⟨i, hi, e⟩ := D.cover (lowOut w) hoS (lowOut_notTriv w)
    refine ⟨i, hi, fun hs => lowOut_notSym w ?_⟩
    have e' : norm (g i) = norm (lowOut w) := by rw [norm_eq_self (D.z0 i hi), e]
    exact closed_norm (fun op u v => sym2_op op u v) e' hs
  obtain ⟨hi0, hns⟩ := Nat.find_spec hex
  have hmin : ∀ l < Nat.find hex, Sym2 (pos 0 0) (pos 1 0) (g l) := fun l hl => by
    by_contra h; exact Nat.find_min hex hl ⟨by omega, h⟩
  have symWire : ∀ X : BF (2 * (w + 2)), (Triv X ∨ ∃ l < Nat.find hex, X = g l) →
      ¬Sym2 (pos 0 0) (pos 1 0) X → ∃ (r : Fin 2) (b : Bool), X = fun z => xor b (z (pos r 0)) := by
    intro X hX hnX
    rcases hX with hT | ⟨l, hl, rfl⟩
    · obtain ⟨b, h | h⟩ := triv_notSym hT hnX
      · exact ⟨0, b, h⟩
      · exact ⟨1, b, h⟩
    · exact absurd (hmin l hl) hnX
  refine ⟨Nat.find hex, hi0, hns, ?_, hmin⟩
  have hg := D.gate _ hi0
  by_cases hU : Sym2 (pos 0 0) (pos 1 0) (U (Nat.find hex))
  · by_cases hV : Sym2 (pos 0 0) (pos 1 0) (V (Nat.find hex))
    · exact absurd (hg ▸ sym2_op (op _) _ _ hU hV) hns
    · obtain ⟨r, b, hb⟩ := symWire _ (D.wV _ hi0) hV
      exact ⟨r, b, Or.inr hb⟩
  · obtain ⟨r, b, hb⟩ := symWire _ (D.wU _ hi0) hU
    exact ⟨r, b, Or.inl hb⟩

/-- **Case A.** Two distinct symmetric both-readers (e.g. `a∧b` and `a∨b` computed directly
from the top literals) and the first non-symmetric gate: three `LocalDegen` gates. -/
theorem caseA_three (D : Der S k g op U V) (hW : ∀ p, IsWire S (fun z => sort2 (w + 2) z p))
    {ia io : ℕ} (hia : ia < k) (hio : io < k) (hne : ia ≠ io)
    (hbA : BothReader 0 U V ia) (hbO : BothReader 0 U V io)
    (hsA : Sym2 (pos 0 0) (pos 1 0) (g ia)) (hsO : Sym2 (pos 0 0) (pos 1 0) (g io)) :
    ∃ I : Finset ℕ, I.card = 3 ∧ ∀ i ∈ I, i < k ∧ LocalDegen 0 g U V i := by
  obtain ⟨i0, hi0, hns, hr, -⟩ := first_nonsym_reads D hW
  have h1 : ia ≠ i0 := fun h => hns (h ▸ hsA)
  have h2 : io ≠ i0 := fun h => hns (h ▸ hsO)
  refine ⟨{ia, io, i0}, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (by simp [hne, h1]), Finset.card_pair h2]
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact ⟨hia, localDegen_of_reads hbA.reads⟩
    · exact ⟨hio, localDegen_of_reads hbO.reads⟩
    · exact ⟨hi0, localDegen_of_reads hr⟩

/-- **Case A with successors.** Both-readers `ia ≠ io`, any reader `i0` (in practice the first
non-symmetric gate), and successors `sa` of `ia`, `so` of `io`, with `sa, so, i0` distinct:
five `LocalDegen` gates. (`sa`, `so` are never `ia`, `io`: those read only literals.) -/
theorem caseA_succ (D : Der S k g op U V) {ia io i0 sa so : ℕ} (hia : ia < k) (hio : io < k)
    (hi0 : i0 < k) (hsa : sa < k) (hso : so < k) (hne : ia ≠ io)
    (hbA : BothReader 0 U V ia) (hbO : BothReader 0 U V io) (hr : Reads 0 U V i0)
    (h0A : ia ≠ i0) (h0O : io ≠ i0)
    (hA : Succ U V g ia sa) (hO : Succ U V g io so) (h1 : sa ≠ i0) (h2 : so ≠ i0) (h3 : sa ≠ so) :
    ({ia, io, i0, sa, so} : Finset ℕ).card = 5 ∧
      ∀ i ∈ ({ia, io, i0, sa, so} : Finset ℕ), i < k ∧ LocalDegen 0 g U V i := by
  have nA : ∀ x, BothReader 0 U V x → sa ≠ x := fun x hx h => hA.not_bothReader D hia (h ▸ hx)
  have nO : ∀ x, BothReader 0 U V x → so ≠ x := fun x hx h => hO.not_bothReader D hio (h ▸ hx)
  refine ⟨?_, ?_⟩
  · have a1 := nA ia hbA; have a2 := nA io hbO; have b1 := nO ia hbA; have b2 := nO io hbO
    rw [Finset.card_insert_of_notMem (by simp [hne, h0A, Ne.symm a1, Ne.symm b1]),
      Finset.card_insert_of_notMem (by simp [h0O, Ne.symm a2, Ne.symm b2]),
      Finset.card_insert_of_notMem (by simp [Ne.symm h1, Ne.symm h2]), Finset.card_pair h3]
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact ⟨hia, localDegen_of_reads hbA.reads⟩
    · exact ⟨hio, localDegen_of_reads hbO.reads⟩
    · exact ⟨hi0, localDegen_of_reads hr⟩
    · exact ⟨hsa, localDegen_of_succ_both D hsa hia hbA hA⟩
    · exact ⟨hso, localDegen_of_succ_both D hso hio hbO hO⟩

/-- **Case A1.** Case A, and the first non-symmetric gate `i0` is itself a both-reader
(`a∧¬b` or `¬a∧b`) with a successor `s`: four `LocalDegen` gates. -/
theorem caseA1_four (D : Der S k g op U V) {ia io i0 s : ℕ} (hia : ia < k) (hio : io < k)
    (hi0 : i0 < k) (hs : s < k) (hne : ia ≠ io) (hbA : BothReader 0 U V ia)
    (hbO : BothReader 0 U V io) (hb0 : BothReader 0 U V i0) (h0A : ia ≠ i0) (h0O : io ≠ i0)
    (hS : Succ U V g i0 s) :
    ∃ I : Finset ℕ, I.card = 4 ∧ ∀ i ∈ I, i < k ∧ LocalDegen 0 g U V i := by
  have n1 : s ≠ ia := fun h => hS.not_bothReader D hi0 (h ▸ hbA)
  have n2 : s ≠ io := fun h => hS.not_bothReader D hi0 (h ▸ hbO)
  have n3 : s ≠ i0 := fun h => hS.not_bothReader D hi0 (h ▸ hb0)
  refine ⟨{ia, io, i0, s}, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (by simp [hne, h0A, Ne.symm n1]),
      Finset.card_insert_of_notMem (by simp [h0O, Ne.symm n2]), Finset.card_pair (Ne.symm n3)]
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact ⟨hia, localDegen_of_reads hbA.reads⟩
    · exact ⟨hio, localDegen_of_reads hbO.reads⟩
    · exact ⟨hi0, localDegen_of_reads hb0.reads⟩
    · exact ⟨hs, localDegen_of_succ_both D hs hi0 hb0 hS⟩

/-- **Class loss from local gates plus one merge.** A set `I` of `LocalDegen` gates and one more
gate `m ∉ I` that is degenerate in any way (e.g. merges non-locally with an earlier class) lose
`|I| + 1` classes under the tie at `j`. -/
theorem loss_of_local_add (D : Der S k g op U V) (j : Fin (w + 2)) (I : Finset ℕ)
    (hI : ∀ i ∈ I, i < k ∧ LocalDegen j g U V i) {m : ℕ} (hm : m < k) (hmI : m ∉ I)
    (hd : Degen (embAt w j) g U V m) :
    N (S.image (precomp (embAt w j))) + (I.card + 1) ≤ N S := by
  have := degenerate_drop (embAt w j) (embAt_atom w j) D (insert m I) (by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨hm, hd⟩
    · exact ⟨(hI i hi).1, degen_of_local j g U V op i (D.gate i (hI i hi).1) (hI i hi).2⟩)
  rwa [Finset.card_insert_of_notMem hmI] at this

/-- **Case A with successors, plus one merge: loss ≥ 6** under the top `0`-tie. -/
theorem caseA_succ_merge_six (D : Der S k g op U V) {ia io i0 sa so m : ℕ} (hia : ia < k)
    (hio : io < k) (hi0 : i0 < k) (hsa : sa < k) (hso : so < k) (hne : ia ≠ io)
    (hbA : BothReader 0 U V ia) (hbO : BothReader 0 U V io) (hr : Reads 0 U V i0)
    (h0A : ia ≠ i0) (h0O : io ≠ i0)
    (hA : Succ U V g ia sa) (hO : Succ U V g io so) (h1 : sa ≠ i0) (h2 : so ≠ i0) (h3 : sa ≠ so)
    (hm : m < k) (hmI : m ∉ ({ia, io, i0, sa, so} : Finset ℕ)) (hd : Degen (embAt w 0) g U V m) :
    N (S.image (precomp (embAt w 0))) + 6 ≤ N S := by
  obtain ⟨hc, hI⟩ := caseA_succ D hia hio hi0 hsa hso hne hbA hbO hr h0A h0O hA hO h1 h2 h3
  have := loss_of_local_add D 0 _ hI hm hmI hd
  rwa [hc] at this

end SortVsCheck

#print axioms SortVsCheck.first_nonsym_reads
#print axioms SortVsCheck.caseA_three
#print axioms SortVsCheck.caseA_succ
#print axioms SortVsCheck.caseA1_four
#print axioms SortVsCheck.loss_of_local_add
#print axioms SortVsCheck.caseA_succ_merge_six
