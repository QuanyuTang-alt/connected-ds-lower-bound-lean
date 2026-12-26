module

public import ConnectedDS.SlotLink
public import ConnectedDS.ChainFixed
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

namespace Link

open Fixed Links QuaternionWord
variable {n : ℕ} (u v : Fin n) (b cut : Bool)

theorem incident_eq (x : Fin n) (t : Slot n) :
    incident x t = ind (after x = t ∨ before x = t) := by
  by_cases ha : after x = t
  · have hb : before x ≠ t := by
      intro h
      have := after_before.mp (ha.trans h.symm);omega
    simp [incident,ha,hb,Ne.symm hb]
  · by_cases hb : before x = t
    · simp [incident,hb,ha,Ne.symm ha]
    · simp [incident,ha,hb,Ne.symm ha,Ne.symm hb]

theorem path_slots (h : 2 ≤ n) (a : Fin B → Letters I d g) (j k : Fin B) (t : Fin 3) :
    (slots u v b cut true true).atAddr a j k =
      if cut = true ∧ (lin j u).val = 0 then 0 else
        path (B*n) (lin j u) ((lin k v,b),t) := by
  rw [slots_at _ _ _ _ _ _ h,path,of_apply,incident_eq]
  simp only [true_and]

@[expose] def chainSlot (x : Side) (t : Index) : Link B I d g :=
  match x with
  | .inl i => slots u v b false false (decide (i = t))
  | .inr i => slots u v b false (decide (i = t)) false

theorem chainSlot_mob (x : Side) (t : Index) :
    (chainSlot (B := B) (I := I) (d := d) (g := g) u v b x t).mob = false := by
  cases x <;> exact slots_mob _ _ _ _ _ _

theorem chain_slots (h : 2 ≤ n) (a : Fin B → Letters I d g) (j k : Fin B)
    (x : Side) (t : Index) :
    (chainSlot u v b x t).atAddr a j k =
      chainFixed (B*n) (lin j u,x) ((lin k v,b),t) := by
  cases x with
  | inl i =>
    rw [chainSlot,slots_at _ _ _ _ _ _ h]
    simp only [Bool.false_eq_true,false_and,ite_false,false_or,decide_eq_true_eq,
      chainFixed,of_apply,endpoint,Sum.elim_inl,Prod.mk.injEq,ind]
    split_ifs <;> grind
  | inr i =>
    rw [chainSlot,slots_at _ _ _ _ _ _ h]
    simp only [Bool.false_eq_true,false_and,ite_false,or_false,decide_eq_true_eq,
      chainFixed,of_apply,endpoint,Sum.elim_inr,Prod.mk.injEq,ind]
    split_ifs <;> grind

end Link

end Cells
end ConnectedDS
