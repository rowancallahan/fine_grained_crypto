module

public import SortVsCheck.Tiny.Sort22dFin
public import SortVsCheck.Tiny.Sort22dData

/-!
# Splitting the finite searches of `Fin9` into separately kernel-checked subtrees

`gsearchX`/`gm` are unfolded one node at a time: the children list of a node is a closed
computation (`kidsX`, `kidsM`), so a node's statement follows from the statements of its children
(`gsearchX_split`, `gm_split`).  Generated files `Sort22dChunk*.lean` prove each small subtree by
`decide +kernel` and assemble the larger ones with these lemmas.
-/

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits
open scoped Classical

namespace Sort22d

open Sort22b Sort22c

/-- Candidates (children) of a node of `gsearchX`. -/
def kidsX (adm : ℕ → Bool) (tg : List ℕ) (k : ℕ) (L : List ℕ) : List ℕ :=
  dedupN ((pairsFrom (ws L)).filter fun x =>
    ((uncT tg L).length != k + 1 || (uncT tg L).any (fun t => hit t x)) && adm x &&
      newc L x && canonP 0 L (prevCands L) x)

theorem all_of_forall {l : List ℕ} {f : ℕ → Bool} (h : ∀ x ∈ l, f x = true) :
    l.all f = true := List.all_eq_true.2 h

theorem gsearchX_split {adm : ℕ → Bool} {tg : List ℕ} {fin : List ℕ → Bool} {k : ℕ} {L : List ℕ}
    (h0 : (if (uncT tg L).length == 0 then fin L else true) = true) (ks : List ℕ)
    (hk : kidsX adm tg k L = ks)
    (h1 : ∀ x ∈ ks, gsearchX adm tg fin k (x :: L) = true) :
    gsearchX adm tg fin (k + 1) L = true := by
  have e : gsearchX adm tg fin (k + 1) L =
      ((if (uncT tg L).length == 0 then fin L else true) &&
        (decide (k + 1 < (uncT tg L).length) ||
          (kidsX adm tg k L).all fun x => gsearchX adm tg fin k (x :: L))) := rfl
  rw [e, h0, hk, Bool.true_and, all_of_forall h1, Bool.or_true]

/-- Candidates (children) of a node of `gm`. -/
def kidsM (tg : List ℕ) (k : ℕ) (L : List ℕ) : List ℕ :=
  dedupN ((pairsFrom (ws L)).filter fun x =>
    ((uncT tg L).length != k + 1 || (uncT tg L).any (fun t => hit t x)) &&
      !((ws L).contains x) && (x != 0) && canonP 2 L (prevCands L) x)

theorem gm_split {p : ℕ} {U0 U1 : List ℕ} {FM0 FM1 : List (ℕ × ℕ)} {tg : List ℕ} {K k : ℕ}
    {L : List ℕ}
    (hu : ((uncT tg L).length != 0) = true) (ks : List ℕ) (hk : kidsM tg k L = ks)
    (h1 : ∀ x ∈ ks, gm p U0 U1 tg K k (x :: L) (stF p false U0 FM0 (x :: L))
      (stF p true U1 FM1 (x :: L)) = true) :
    gm p U0 U1 tg K (k + 1) L (stF p false U0 FM0 L) (stF p true U1 FM1 L) = true := by
  have e : gm p U0 U1 tg K (k + 1) L (stF p false U0 FM0 L) (stF p true U1 FM1 L) =
      (!(okS p K L (stF p false U0 FM0 L) (stF p true U1 FM1 L)) ||
        ((uncT tg L).length != 0 &&
          (decide (k + 1 < (uncT tg L).length) ||
            (kidsM tg k L).all fun x =>
              gm p U0 U1 tg K k (x :: L) (stF p false U0 FM0 (x :: L))
                (stF p true U1 FM1 (x :: L))))) := rfl
  rw [e, hu, hk, all_of_forall h1, Bool.or_true, Bool.true_and, Bool.or_true]

end Sort22d
end SortVsCheck
