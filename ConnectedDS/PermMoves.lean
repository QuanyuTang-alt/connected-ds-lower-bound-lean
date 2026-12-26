module

public import ConnectedDS.LayoutSum
public import ConnectedDS.SlotLink
public import ConnectedDS.BlockRows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Cells

variable {B d g : ℕ} {I R C K : Type}

open Rectangle

@[expose] def subperm (i : I) (l : Letters I d g) : Equiv.Perm (Fin d × Fin g) where
  toFun x := (x.1,l i x.1 x.2)
  invFun x := (x.1,(l i x.1).symm x.2)
  left_inv x := by simp
  right_inv x := by simp

@[expose] def placePerm (i : I) (l : Letters I d g) : Equiv.Perm (Fin (d*g)) :=
  finProdFinEquiv.symm.trans ((subperm i l).trans finProdFinEquiv)

theorem pos_perm (i : I) (l : Letters I d g) (r : Fin (d*g)) :
    pos (placePerm i l r) = ((pos r).1, l i (pos r).1 (pos r).2) := by
  simp only [pos,placePerm,Equiv.trans_apply,Equiv.symm_apply_apply];rfl

theorem place_named (i : I) (r s : Fin (d*g)) :
    Named (fun l : Letters I d g => delta (placePerm i l r) s) := by
  have hinj (l : Letters I d g) :
      placePerm i l r = s ↔ (pos r).1 = (pos s).1 ∧ l i (pos r).1 (pos r).2 = (pos s).2 := by
    have hh : Function.Injective (@pos g d) := finProdFinEquiv.symm.injective
    rw [← hh.eq_iff,pos_perm,Prod.ext_iff]
  by_cases h : (pos r).1 = (pos s).1
  · refine ⟨.inr (i,(pos r).1,(pos r).2,(pos s).2), fun l => ?_⟩
    by_cases he : l i (pos r).1 (pos r).2 = (pos s).2 <;>
      simp only [flagFn,delta,hinj,h,true_and]
  · simp only [delta,hinj,h,false_and,ite_false];exact named_zero

@[expose] def headPerm {n : ℕ} (e : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) where
  toFun := Fin.cases 0 (fun i => (e i).succ)
  invFun := Fin.cases 0 (fun i => (e.symm i).succ)
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv i := by cases i using Fin.cases <;> simp

@[simp] theorem head_zero {n : ℕ} (e : Equiv.Perm (Fin n)) : headPerm e 0 = 0 := rfl
@[simp] theorem head_succ {n : ℕ} (e : Equiv.Perm (Fin n)) (i : Fin n) :
    headPerm e i.succ = (e i).succ := by simp [headPerm]

theorem head_named (i : I) (r s : Fin (d*g+1)) :
    Named (fun l : Letters I d g => delta (headPerm (placePerm i l) r) s) := by
  cases r using Fin.cases <;> cases s using Fin.cases
  · simp [delta];exact named_one
  · rename_i s;simp [delta,Ne.symm (Fin.succ_ne_zero s)];exact named_zero
  · simp [delta];exact named_zero
  · rename_i r s
    obtain ⟨q,hq⟩ := place_named i r s
    refine ⟨q,fun l => ?_⟩
    by_cases h : placePerm i l r = s <;> simp [hq,delta,h]

theorem prod_named (i : I) (r s : Fin (d*g) × R) :
    Named (fun l : Letters I d g =>
      delta (Equiv.prodCongr (placePerm i l) (Equiv.refl R) r) s) := by
  rcases r with ⟨r,x⟩;rcases s with ⟨s,y⟩
  by_cases h : x = y
  · obtain ⟨q,hq⟩ := place_named i r s
    refine ⟨q,fun l => ?_⟩
    by_cases he : placePerm i l r = s <;> simp [hq,h,delta,he]
  · simp [delta,h];exact named_zero

end Cells
end ConnectedDS
