module

public import ConnectedDS.RectangleMoves
public import ConnectedDS.SlotIncidence
public import ConnectedDS.PathRealization
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Filter Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

open Cells
namespace Scheme
variable {S : Scheme} {K R D W : Type} {d : ℕ}

open Rectangle Links QuaternionWord
variable {I : Type}

abbrev PCols (S : Scheme) := S.PrivateCol ⊕ (Fixed.Slot (S.d*S.g+1) × Fin 3)
abbrev PRole (S : Scheme) := S.PathSlot ⊕ S.PCols

@[expose] def headLink (S : Scheme) (cut : Bool) : Link S.B I S.d S.g :=
  Link.same (fun j => ¬(cut = true ∧ endAt false j))
    (fun _ _ h => by dsimp only;rw [h false])

@[expose] def entryP (S : Scheme) (h : 1024 ≤ S.g) (i : I) (cut : Bool)
    (u : S.PathSlot) : S.PCols → Link S.B I S.d S.g
  | .inl (.inl _) => Fin.cases (S.headLink cut) (fun _ => .blank) u
  | .inl (.inr c) => Fin.cases .blank (fun r => Link.entry (S.pathArray h) i r () c) u
  | .inr ((v,b),_) => Link.slots u v b cut true true

theorem entryP_modes (h : 1024 ≤ S.g) (i : I) (cut : Bool) (u : S.PathSlot)
    (c : S.PCols) (l : Letters I S.d S.g) (t : Axis) :
    (S.entryP h i cut u c).mode l t =
    (S.entryP h i cut (headPerm (placePerm i l) u) c).mode baseLetter t := by
  rcases c with (w|c)|⟨⟨v,b⟩,y⟩
  · cases u using Fin.cases <;> simp [entryP,Link.mode,headLink,Link.same,Link.stationary,Link.blank]
  · cases u using Fin.cases with
    | zero => rfl
    | succ r => simpa only [entryP,head_succ,Fin.cases_succ] using
        Link.entry_mode (B := S.B) (S.pathArray h) i r () c l t
  · simp [entryP,Link.mode,Link.slots_mob]

@[expose] def colP (S : Scheme) : Fin S.B × S.PCols ≃ S.PathCols where
  toFun
    | (j,.inl c) => .inl (j,c)
    | (j,.inr ((v,b),t)) => .inr ((lin j v,b),t)
  invFun
    | .inl (j,c) => (j,.inl c)
    | .inr ((v,b),t) =>
      ((finProdFinEquiv.symm v).1,.inr (((finProdFinEquiv.symm v).2,b),t))
  left_inv := by rintro ⟨j,c|⟨⟨v,b⟩,t⟩⟩ <;> simp [lin,-finProdFinEquiv_symm_apply]
  right_inv := by rintro (⟨j,c⟩|⟨⟨v,b⟩,t⟩) <;> simp [lin,-finProdFinEquiv_symm_apply]

@[expose] def rowP (S : Scheme) : Fin S.B × S.PathSlot ≃ S.PathRows where
  toFun x := (lin x.1 x.2,())
  invFun y := finProdFinEquiv.symm y.1
  left_inv _ := finProdFinEquiv.symm_apply_apply _
  right_inv _ := Prod.ext (finProdFinEquiv.apply_symm_apply _) (Subsingleton.elim _ _)

theorem entryP_private (h : 1024 ≤ S.g) (i : I) (cut : Bool) (u : S.PathSlot)
    (c : S.PrivateCol) (a : Fin S.B → Letters I S.d S.g) (j k : Fin S.B) :
    (S.entryP h i cut u (.inl c)).atAddr a j k =
      if cut = true ∧ (lin j u).val = 0 then 0 else
        if j = k then S.privateBlock h (fun j => a j i) j u c else 0 := by
  cases u using Fin.cases with
  | zero =>
    cases c with
    | inl w =>
      have he : endAt false j ↔ j.val = 0 := Iff.rfl
      simp only [lin_zero,entryP,Fin.cases_zero,headLink,Link.same,Link.stationary,Link.atAddr,he,
        Bool.false_eq_true,ite_false,privateBlock,submatrix_apply,id_eq,pathIndex,
        fromBlocks_apply₁₁,Matrix.one_apply,Subsingleton.elim () w,ite_true,ind,Fin.val_zero]
      split_ifs <;> grind
    | inr c => simp [entryP,privateBlock,pathIndex,Link.atAddr,Link.blank]
  | succ r =>
    have he : (lin j r.succ).val ≠ 0 := by simp only [ne_eq,lin_zero,Fin.val_succ];omega
    cases c with
    | inl w => simp [entryP,privateBlock,pathIndex,Link.atAddr,Link.blank]
    | inr c =>
      simp only [entryP,Fin.cases_succ,Link.entry_at,privateBlock,submatrix_apply,id_eq,
        pathIndex,fromBlocks_apply₂₂,he,and_false,ite_false]

theorem entryP_eq (h : 1024 ≤ S.g) (i : I) (cut : Bool)
    (a : Fin S.B → Letters I S.d S.g) (x : Position S.B S.PathSlot) (y : Position S.B S.PCols) :
    (S.entryP h i cut x.2 y.2).atAddr a x.1 y.1 =
      S.pathRect h (fun j => a j i) cut (S.rowP x) (S.colP y) := by
  rcases x with ⟨j,u⟩;rcases y with ⟨k,c|⟨⟨v,b⟩,t⟩⟩
  · simp only [entryP_private,pathRect,of_apply,rowP,colP,Equiv.coe_fn_mk,longPath,
      fromCols_apply_inl,privateArray,submatrix_apply,lin,Equiv.symm_apply_apply,stacked,id_eq]
  · exact Link.path_slots u v b cut (by have := S.q_pos; unfold q at this; rw [mul_comm];omega) a j k t

end Scheme
end ConnectedDS
