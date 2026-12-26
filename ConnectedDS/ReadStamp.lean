module

public import ConnectedDS.BitDigits
public import ConnectedDS.CellEdges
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

theorem coord_at (x : Site B R) (m : Mode) :
    let t := kind x.2
    let g := coord (right X (role t)) (address B R X m)
    M.val.apply g (M.place x) = g (.inr x) := by
  let t := kind x.2
  let c (m : Mode) := coord (right X (role t)) (address B R X m)
  let U := (LinearMap.proj (M.place x) : (W → ℝ) →ₗ[ℝ] ℝ).comp M.val.apply -
    (LinearMap.proj (.inr x) : ((X ⊕ Site B R) → ℝ) →ₗ[ℝ] ℝ)
  have hu (f) (hf : Static f) : U (right X f) = 0 := sub_eq_zero.mpr (M.visit hf x)
  have hb (b : Bool) : U (c (.inl b)) = 0 := by
    apply sub_eq_zero.mpr
    change M.val.apply (coord (right X (role t)) (address B R X (.inl b))) (M.place x) =
      coord (right X (role t)) (address B R X (.inl b)) (.inr x)
    rw [M.shift_address (M.loc x).has]
    have hh : M.addr t (M.place x) = x.1.val := (M.loc x).whereAt
    rw [hh]
    simp [coord,role,delta,t,address,tally]
  apply sub_eq_zero.mp
  change U (c m) = 0
  rcases m with b|(_|_)
  · exact hb b
  · have hh := congrArg U (initial_id (X := X) T t)
    simp only [map_add,hu _ (zone_static _ _),hu _ (role_static _),add_zero] at hh
    exact hh.symm.trans (hb false)

  · have hh := congrArg U (final_id (X := X) T t)
    simp only [map_add,map_smul,hu _ (zone_static _ _),hu _ (role_static _),smul_zero,add_zero] at hh
    change U (c (.inl false)) + U (c (.inr true)) = 0 at hh
    rwa [hb,zero_add] at hh

theorem read_stamp (x : Site B R) (t : Kind R) (m : Mode) (i : Fin d) :
    M.probe (stamp t m i.val) (M.place x) = stamp t m i.val x := by
  by_cases h : t = kind x.2
  · subst t
    have hh := M.coord_at x m
    have ht := M.tracked (kind x.2) m
    dsimp only at hh
    rw [coord_expand _ _ ht.small,map_sum,Finset.sum_apply,Finset.sum_apply] at hh
    simp only [map_smul,Pi.smul_apply,smul_eq_mul] at hh
    have he := num_inj _ _ (fun j => (ht.bits j).2 (M.place x))
      (fun j => (ht.bits j).1 (.inr x)) hh
    have hf (k : ℕ) : tag (right X (role (kind x.2))) (address B R X m) k =
        right X (stamp (kind x.2) m k) := by
      funext v; cases v <;> simp [tag,stamp,address]
    simp only [hf] at he
    exact congrFun he i
  · have hz : stamp t m i.val x = 0 := by simp [stamp,tag,role,delta,h]
    rw [hz]
    apply (M.probe_binary (M.digits t m i) _).resolve_right
    intro hh
    have ht := M.sub (M.digits t m i) (M.whole t) (tag_sub _ _ _) _ hh
    exact h (M.one_kind ht (M.loc x).has)

end Comparison

end Cells
end ConnectedDS
