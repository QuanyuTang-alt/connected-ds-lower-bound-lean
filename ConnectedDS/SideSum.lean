module

public import ConnectedDS.SideSupport
public import ConnectedDS.SideAction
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
variable {B d : ℕ} {R K L D X W : Type}
  {T : Board B R K L D} {a : Fin B → L} {P : Marked X K}
  {Q : Marked W (K ⊕ Code R D d)}
  [Fintype X] [Fintype W] [Fintype R]

namespace Comparison
variable (M : Comparison T a P d Q)

theorem diff_place (i : Axis) (l : D) (x : Site B R) :
    M.difference i l (M.place x) = box (side i true) (fun j => M.value i l j true) x +
      box (side i false) (fun j => M.value i l j false) x := by
  rcases x with ⟨j,z|⟨s,p⟩⟩
  · by_cases ht : z = side i true
    · subst z;simp [box,side,delta];rfl
    by_cases hf : z = side i false
    · subst z;simp [box,side,delta];rfl
    rw [M.diff_other i l (M.loc (j,.inl z)).has (by
      intro b;cases b <;> simp [kind,hf,ht])]
    simp [box,delta,Ne.symm ht,Ne.symm hf]
  · rw [M.diff_other i l (M.loc (j,.inr (s,p))).has (by simp [kind])]
    simp [box]

theorem diff_sum (i : Axis) (l : D) (w : W) :
    (Q.adj *ᵥ M.difference i l) w =
      (∑ j, Q.adj w (M.solo j (side i true)) * M.value i l j true) +
      (∑ j, Q.adj w (M.solo j (side i false)) * M.value i l j false) := by
  rw [mulVec,dotProduct,M.sum_place _ (by
    intro y hy;rw [M.diff_support i l (fun b => hy _),mul_zero])]
  simp only [M.diff_place,mul_add,sum_add_distrib]
  exact congrArg₂ (· + ·) (dot_box _ _ (fun x => Q.adj w (M.place x)))
    (dot_box _ _ (fun x => Q.adj w (M.place x)))

theorem move_diff (i : Axis) (l : D) :
    M.Moves (diffSide i (T.bitval a l)) := by
  have he := M.signals i l
  unfold Observed at he
  rw [signal_decomp,map_add] at he
  have hh := he.2.sub (M.whole (.inl (side i false))).2
  rw [add_sub_cancel_left] at hh
  exact hh

theorem diff_rhs (i : Axis) (l : D) (w : W) :
    (Q.adj *ᵥ M.difference i l) w =
      (∑ t, if t = i then 0 else M.difference t l w) +
      (∑ r, M.probe (slab r (T.bitval a l) (wave i)) w) := by
  have h := M.move_diff i l
  unfold Moves Mirror.Carries at h
  rw [T.image_diff,T.diff_action] at h
  have he : (Q.adj *ᵥ M.difference i l) w =
      M.probe ((∑ t, if t = i then 0 else diffSide t (T.bitval a l)) +
        ∑ r, slab r (T.bitval a l) (wave i)) w := congrFun h.symm w
  rw [he,map_add,map_sum,map_sum,Pi.add_apply,Finset.sum_apply,Finset.sum_apply]
  congr 1
  apply sum_congr rfl
  intro t _
  split
  · rw [map_zero,Pi.zero_apply]
  · rfl

end Comparison

end Cells
end ConnectedDS
