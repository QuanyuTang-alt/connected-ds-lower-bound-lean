module

public import ConnectedDS.RectangleMoves
public import ConnectedDS.SlotIncidence
public import ConnectedDS.ChainRealization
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

abbrev QSlot (S : Scheme) := Fin (S.d*2^S.j) × Side
abbrev QCols (S : Scheme) := Cols S.d (2^S.j) LinkCol ⊕ (Fixed.Slot (S.d*2^S.j) × Index)
abbrev QRole (S : Scheme) := S.QSlot ⊕ S.QCols

@[expose] def entryQ (S : Scheme) (h : 1024 ≤ S.g) (i : I)
    (x : S.QSlot) : S.QCols → Link S.B I S.d S.g
  | .inl c => Link.entry (S.chainArray h) i x.1 x.2 c
  | .inr ((v,b),t) => Link.chainSlot x.1 v b x.2 t

theorem entryQ_modes (h : 1024 ≤ S.g) (i : I) (x : S.QSlot)
    (c : S.QCols) (l : Letters I S.d S.g) (t : Axis) :
    (S.entryQ h i x c).mode l t =
    (S.entryQ h i (Equiv.prodCongr (placePerm i l) (Equiv.refl _) x) c).mode baseLetter t := by
  rcases c with c|⟨⟨v,b⟩,z⟩
  · exact Link.entry_mode (B := S.B) (S.chainArray h) i x.1 x.2 c l t
  · simp [entryQ,Link.mode,Link.chainSlot_mob]

@[expose] def colQ (S : Scheme) : Fin S.B × S.QCols ≃ S.ChainCols where
  toFun
    | (j,.inl c) => .inl (j,c)
    | (j,.inr ((v,b),t)) => .inr ((lin j v,b),t)
  invFun
    | .inl (j,c) => (j,.inl c)
    | .inr ((v,b),t) =>
      ((finProdFinEquiv.symm v).1,.inr (((finProdFinEquiv.symm v).2,b),t))
  left_inv := by rintro ⟨j,c|⟨⟨v,b⟩,t⟩⟩ <;> simp [lin,-finProdFinEquiv_symm_apply]
  right_inv := by rintro (⟨j,c⟩|⟨⟨v,b⟩,t⟩) <;> simp [lin,-finProdFinEquiv_symm_apply]

@[expose] def rowQ (S : Scheme) : Fin S.B × S.QSlot ≃ S.ChainRows where
  toFun x := (lin x.1 x.2.1,x.2.2)
  invFun y := ((finProdFinEquiv.symm y.1).1,(finProdFinEquiv.symm y.1).2,y.2)
  left_inv x := by simp [lin,-finProdFinEquiv_symm_apply]
  right_inv y := by simp [lin,-finProdFinEquiv_symm_apply]

theorem entryQ_eq (h : 1024 ≤ S.g) (i : I)
    (a : Fin S.B → Letters I S.d S.g) (x : Position S.B S.QSlot) (y : Position S.B S.QCols) :
    (S.entryQ h i x.2 y.2).atAddr a x.1 y.1 =
      S.chainRect h (fun j => a j i) (S.rowQ x) (S.colQ y) := by
  rcases x with ⟨j,u,r⟩;rcases y with ⟨k,c|⟨⟨v,b⟩,t⟩⟩
  · simp only [entryQ,chainRect,rowQ,colQ,Equiv.coe_fn_mk,
      fromCols_apply_inl,packed,submatrix_apply,lin,Equiv.symm_apply_apply,stacked,of_apply,id_eq]
    exact Link.entry_at _ _ _ _ _ _ _ _
  · have hn : 2 ≤ S.d*2^S.j := le_trans (by omega : 2 ≤ S.g)
      (Nat.le_mul_of_pos_left S.g S.d_pos)
    exact Link.chain_slots u v b hn a j k r t

end Scheme
end ConnectedDS
