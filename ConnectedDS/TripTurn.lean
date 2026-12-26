module

public import ConnectedDS.Blend
public import ConnectedDS.Trip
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

variable {V I K : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {A B M : Matrix V V ℝ} {E : Matrix V I ℝ} {D L : Matrix I I ℝ}

omit [Fintype V] in
theorem trip_mute (A : Matrix V V ℝ) (E : Matrix V I ℝ) (D : Matrix I I ℝ) :
    mute (withPaths A) (trip E) (withPaths D) = tower (mute A E D) (rest E) := by
  rw [mute,trip_tower]
  ext ((i|i)|i) ((j|j)|j) <;> simp [mute,tower,withPaths,rest]

theorem trip_turn (h : Turn (mute A E D) (mute B E L) M) (he : M * E = E) :
    Turn (mute (withPaths A) (trip E) (withPaths D))
      (mute (withPaths B) (trip E) (withPaths L)) (trip M) := by
  have ht : Mᵀ * E = E := by
    calc
      Mᵀ * E = Mᵀ * (M * E) := by rw [he]
      _ = E := by rw [← Matrix.mul_assoc,show Mᵀ * M = 1 from h.iso,Matrix.one_mul]
  have hg : Eᵀ * M = Eᵀ := by
    have hh := congrArg Matrix.transpose ht
    rwa [transpose_mul,transpose_transpose] at hh
  rw [trip_mute,trip_mute]
  refine ⟨trip_orth h.iso,tower_mul _ _ _ _ h.act ?_⟩
  rw [rest,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.one_mul,
    Matrix.mul_assoc E Eᵀ,hg,← Matrix.mul_assoc M E,he]

omit [DecidableEq V] [DecidableEq I] in
theorem trip_project (E : Matrix V I ℝ) (Y : Matrix V K ℝ) :
    project (trip E) (tripleZero Y) = tripleZero (project E Y) := by
  rw [project,trip_T,trip_zero,trip_zero]
  ext ((i|i)|i) j <;> simp [project,tripleZero]

omit [DecidableEq V] [Fintype V] [DecidableEq I] in
theorem trip_action (E : Matrix V I ℝ) (x y z : I → ℝ) :
    trip E *ᵥ Sum.elim (Sum.elim x y) z =
    Sum.elim (Sum.elim (E *ᵥ x) (E *ᵥ y)) (E *ᵥ z) := by
  rw [trip,fromBlocks_mulVec]
  simp [fromBlocks_mulVec]

end Cells
end ConnectedDS
