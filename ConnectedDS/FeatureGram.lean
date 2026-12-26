module

public import ConnectedDS.Fibre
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
variable {B : ℕ} {R K L D : Type}

variable {d : ℕ} {V : Type} [Fintype V] [DecidableEq V]

@[expose] def Mirror.mat (u : Mirror V V) : Matrix V V ℝ :=
  Matrix.of fun i j => u.apply (delta j) i

theorem Mirror.mat_rotation (u : Mirror V V) : Rotation u.mat := by
  ext i j
  change u.apply (delta i) ⬝ᵥ u.apply (delta j) = _
  rw [u.dot,delta_dot,Matrix.one_apply]
  by_cases h : i = j
  · simp [delta,h]
  · simp [delta,h,Ne.symm h]

omit [DecidableEq V] in
theorem Mirror.mul_mat (u : Mirror V V) (x : V → ℝ) : u.mat *ᵥ x = u.apply x := by
  conv_rhs => rw [delta_expand x,map_sum]
  funext i
  simp [mulVec,dotProduct,Mirror.mat,mul_comm]

abbrev Feature (D : Type) (d : ℕ) := Unit ⊕ Zone ⊕ (Mode × Fin d) ⊕ D ⊕ D × D × Bool

@[expose] def addressCode (b : Bool) : (Unit ⊕ Zone ⊕ Mode × Fin d) → Code R D d
  | .inl _ => .inl (.inl (side 0 b))
  | .inr (.inl e) => .inr (.inl (e,.inl (side 0 b)))
  | .inr (.inr (m,k)) => .inr (.inr (.inl (.inl (side 0 b),m,k)))

@[expose] def featureCode (b : Bool) : Feature D d → Code R D d
  | .inl u => addressCode b (.inl u)
  | .inr (.inl e) => addressCode b (.inr (.inl e))
  | .inr (.inr (.inl u)) => addressCode b (.inr (.inr u))
  | .inr (.inr (.inr (.inl h))) =>
    if b then .inr (.inr (.inr (.inr (.inl (0,h))))) else .inl (.inl (side 0 false))
  | .inr (.inr (.inr (.inr (h,g,t)))) =>
    if b then .inr (.inr (.inr (.inr (.inr (.inr (h,g,t)))))) else .inl (.inl (side 0 false))

namespace Board
variable (T : Board B R K L D) (a : Fin B → L)

@[expose] def data (d : ℕ) : Feature D d → Fin B → ℝ
  | .inl _,_ => 1
  | .inr (.inl e),j => delta e (region j)
  | .inr (.inr (.inl (m,k))),j => ind (digit (tally m j) k.val)
  | .inr (.inr (.inr (.inl h))),j => T.bitval a h j
  | .inr (.inr (.inr (.inr (h,g,t)))),j => T.joint a h g t j

theorem feature_eq (i : Feature D d) : diffSide (R := R) 0 (T.data a d i) =
    T.ink a d (featureCode true i) - T.ink a d (featureCode false i) := by
  rcases i with u|e|⟨m,k⟩|h|⟨h,g,t⟩
  · exact Comparison.diff_one _
  · simp only [featureCode,addressCode,ink,zone_box];rfl
  · funext x
    rcases x with ⟨j,z|⟨r,p⟩⟩ <;>
      simp [diffSide,featureCode,addressCode,ink,stamp,tag,data,role_box,box]
  · change _ = chooseSide 0 _ - role _
    rw [signal_decomp,add_sub_cancel_left];rfl
  · change _ = chooseSide 0 _ - role _
    rw [signal_decomp,add_sub_cancel_left];rfl
end Board

end Cells
end ConnectedDS
