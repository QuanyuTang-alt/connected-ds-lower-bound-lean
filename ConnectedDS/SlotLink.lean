module

public import ConnectedDS.SlotArith
public import ConnectedDS.LinkFixed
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

open Fixed
variable {n : ℕ} (u v : Fin n) (b cut p q : Bool)

/-- Local incidences, including a possible cut at the first row. -/
@[expose] def here (u v : Fin n) (b cut p q : Bool) (j : Fin B) :=
  ¬(cut = true ∧ endAt false j ∧ u.val = 0) ∧
   ((p = true ∧ u = v ∧ b = false) ∨ (q = true ∧
    ((b = true ∧ u = v ∧ endAt false j ∧ u.val = 0) ∨
      (b = false ∧ v.val + 1 = u.val))))

theorem here_ends : UniformEnds (B := B) (here u v b cut p q) := by
  intro j k h;unfold here;rw [h false]

@[expose] def slots : Link B I d g :=
  if b = false ∧ q = true ∧ v.val + 1 = n ∧ u.val = 0 then backward
  else same _ (here_ends u v b cut p q)

theorem slots_mob : (slots (B := B) (I := I) (d := d) (g := g) u v b cut p q).mob = false := by
  unfold slots;split <;> rfl

theorem slots_at (hn : 2 ≤ n) (a : Fin B → Letters I d g) (j k : Fin B) :
    (slots u v b cut p q).atAddr a j k =
      if cut = true ∧ (lin j u).val = 0 then 0
      else ind ((p = true ∧ after (lin j u) = (lin k v,b)) ∨
        (q = true ∧ before (lin j u) = (lin k v,b))) := by
  simp only [atAddr,slots_mob,Bool.false_eq_true,ite_false]
  have hz (h : Prop) : (if cut = true ∧ (lin j u).val = 0 then 0 else ind h) =
      ind (¬(cut = true ∧ (lin j u).val = 0) ∧ h) := by
    by_cases hc : cut = true ∧ (lin j u).val = 0 <;> simp only [hc,ite_false,ite_true,not_true_eq_false,not_false_eq_true,false_and,true_and,ind_false (not_false)]
  rw [hz]
  have ha (t : Bool) : after (lin j u) = (lin k v,t) ↔ j = k ∧ u = v ∧ t = false := by
    simp only [after,Prod.mk.injEq,lin_eq];grind
  cases b
  · have he : before (lin j u) = (lin k v,false) ↔
        (j = k ∧ v.val + 1 = u.val) ∨ (j.val = k.val+1 ∧ v.val + 1 = n ∧ u.val = 0) :=
      before_after.trans (lin_succ j k u v)
    rw [ha,he,lin_zero]
    unfold slots;split
    · change ind (j.val = k.val+1) = _
      congr 1; apply propext;grind
    · change ind (j = k ∧ here u v false cut p q j) = _
      congr 1; apply propext
      simp only [here,endAt,Bool.false_eq_true,ite_false];grind
  · rw [ha,before_true,lin_eq,lin_zero]
    simp only [slots,Bool.true_eq_false,false_and,ite_false]
    change ind (j = k ∧ here u v true cut p q j) = _
    congr 1;apply propext
    simp only [here,endAt,Bool.false_eq_true,ite_false];grind

end Link

end Cells
end ConnectedDS
