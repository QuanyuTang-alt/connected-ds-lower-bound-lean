module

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

theorem read_difference (i : Axis) (l : D) (x : Site B R) :
    M.difference i l (M.place x) = diffSide i (T.bitval M.guess l) x := by
  rw [M.diff_place]
  rcases x with ⟨j,z|⟨r,p⟩⟩ <;>
    simp [diffSide,box,M.signed_value,tone]; ring

theorem read_side (i : Axis) (l : D) (x : Site B R) :
    M.probe (chooseSide i (T.bitval a l)) (M.place x) = chooseSide i (T.bitval M.guess l) x := by
  rw [signal_decomp,signal_decomp,map_add,Pi.add_apply,M.visit (role_static _),Pi.add_apply]
  exact congrArg _ (M.read_difference i l x)

theorem read_half (i : Axis) (l : D) (r : R) (x : Site B R) :
    M.probe (halfChoice i (T.bitval a l) r) (M.place x) = halfChoice i (T.bitval M.guess l) r x := by
  rw [half_decomp,half_decomp,map_add,Pi.add_apply,Pi.add_apply,M.read_wave,
    M.visit (flat_static _ (by rw [dotProduct_comm,half_spin]))]

omit [Fintype R] in
theorem xor_eq (T : Board B R K L D) (a : Fin B → L) (l g : D) :
    chooseSide (R := R) 0 (T.joint a l g true) =
      chooseSide 0 (T.bitval a l) + chooseSide 0 (T.bitval a g) -
      (2:ℝ) • chooseSide 0 (T.joint a l g false) + role (.inl (side 0 false)) := by
  rw [role_box]
  funext x
  rcases x with ⟨j,z|⟨r,p⟩⟩ <;> simp [chooseSide,box,Board.joint,parity]; ring

theorem read_joint (l g : D) (b : Bool) (x : Site B R) :
    M.probe (chooseSide 0 (T.joint a l g b)) (M.place x) = chooseSide 0 (T.joint M.guess l g b) x := by
  have hh := congrFun (congrArg M.probe (xor_eq (R := R) T a l g)) (M.place x)
  simp only [map_add,map_sub,map_smul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    M.visit (role_static _),M.read_side] at hh
  have ht := congrFun (xor_eq (R := R) T M.guess l g) x
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at ht
  have h0 := M.probe_binary (M.joints l g false) (M.place x)
  have h1 := (M.probe_binary (M.joints l g true) (M.place x)).bounds
  have g0 := choose_binary (T.joint_binary M.guess l g false) 0 x
  have g1 := (choose_binary (T.joint_binary M.guess l g true) 0 x).bounds
  cases b <;> rcases h0 with h0|h0 <;> rcases g0 with g0|g0 <;> linarith

end Comparison

end Cells
end ConnectedDS
