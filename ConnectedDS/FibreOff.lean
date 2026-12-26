module

public import ConnectedDS.Masks
import Mathlib.Tactic.LinearCombination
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
variable {B d : ℕ} {R K L D : Type} {a b : Fin B → L}
  {T : Board B R K L D} {u : Mirror (Fin B) (Fin B)}

variable [Fintype R]

theorem rest_basis (j : Fin B) (z : Local R) :
    rest (fibre B R) *ᵥ basis j z = 0 := by
  funext x
  exact congrFun (congrFun (rest_off fibre_orth) x) (j,z)

theorem rest_diff (i : Axis) (x : Fin B → ℝ) : rest (fibre B R) *ᵥ diffSide i x = 0 := by
  have he : diffSide (R := R) i x = ∑ j, (2*coeff*x j) • basis j (.inl i) := by
    funext v
    rcases v with ⟨k,z|⟨r,p⟩⟩
    · simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,basis,diffSide,Pi.sub_apply,box]
      rw [sum_eq_single_of_mem k (mem_univ _)]
      · simp only [show delta k k = 1 by simp [delta],mul_one]
        linear_combination -2*x k*(delta (side i true) z - delta (side i false) z) * coeff_sq
      · intro j _ hj;simp [delta,hj]
    · simp [diffSide,basis,box]
  simp only [he,mulVec_sum,mulVec_smul,rest_basis,smul_zero,sum_const_zero]

theorem rest_wave (r : R) (i : Axis) (x : Fin B → ℝ) :
    rest (fibre B R) *ᵥ slab r x (wave i) = 0 := by
  have he : slab r x (wave i) = ∑ j, (4*x j) • basis j (.inr (r,i)) := by
    funext v;rcases v with ⟨k,z|⟨s,p⟩⟩
    · simp [basis,slab,sheet]
    · simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,basis,slab,sheet]
      rw [sum_eq_single_of_mem k (mem_univ _)]
      · simp only [show delta k k = 1 by simp [delta]];ring
      · intro j _ hj;simp [delta,hj]
  simp only [he,mulVec_sum,mulVec_smul,rest_basis,smul_zero,sum_const_zero]

end Cells
end ConnectedDS
