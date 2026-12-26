module

public import ConnectedDS.Spine
public import ConnectedDS.Blend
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

abbrev Local (R : Type) := Axis ⊕ R × Axis
abbrev Modes (B : ℕ) (R : Type) := Fin B × Local R
@[expose] def coeff := Real.sqrt 2 / 2
theorem coeff_sq : coeff * coeff = 1/2 := by
  unfold coeff
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

@[expose] def basis (j : Fin B) : Local R → Site B R → ℝ
  | .inl i => diffSide i (fun k => coeff * delta j k)
  | .inr (r,i) => slab r (delta j) (fun p => wave i p / 4)

@[expose] def fibre (B : ℕ) (R : Type) : Matrix (Site B R) (Modes B R) ℝ :=
  Matrix.of fun v x => basis x.1 x.2 v

variable [Fintype R]
theorem dot_basis_side (f : Site B R → ℝ) (j : Fin B) (i : Axis) :
    f ⬝ᵥ basis j (.inl i) =
      coeff * (f (j,.inl (side i true)) - f (j,.inl (side i false))) := by
  rw [basis,diffSide,dotProduct_sub,dot_box,dot_box]
  simp [delta,mul_ite];ring

theorem dot_basis_cell (f : Site B R → ℝ) (j : Fin B) (r : R) (i : Axis) :
    f ⬝ᵥ basis j (.inr (r,i)) =
      ((fun p => f (j,.inr (r,p))) ⬝ᵥ wave i) / 4 := by
  rw [basis,dot_slab]
  simp only [dotProduct,div_eq_mul_inv,← mul_assoc,← sum_mul]

theorem basis_dot (j k : Fin B) (u v : Local R) :
    basis j u ⬝ᵥ basis k v = delta (j,u) (k,v) := by
  rcases u with i|⟨r,i⟩ <;> rcases v with t|⟨s,t⟩
  · rw [dot_basis_side,basis,diffSide_eq,diffSide_eq]
    by_cases hj : j = k <;> by_cases hi : i = t <;>
      simp [tone,delta,hj,hi]; nlinarith [coeff_sq]
  · rw [dot_basis_cell,basis]
    simp [diffSide,box,delta]
  · rw [dot_basis_side];simp [basis,slab,sheet,delta]
  · rw [dot_basis_cell,basis]
    have he : (fun p => slab r (delta j) (fun q => wave i q / 4) (k,.inr (s,p))) =
        (delta r s * delta j k / 4) • wave i := by
      funext p;simp [slab,sheet];ring
    rw [he,smul_dotProduct,wave_dot,smul_eq_mul]
    by_cases hj : j = k <;> by_cases hr : r = s <;> by_cases hi : i = t <;>
      norm_num [hj,hr,hi,delta]

theorem fibre_orth : (fibre B R)ᵀ * fibre B R = 1 := by
  ext ⟨j,u⟩ ⟨k,v⟩
  rw [Matrix.one_apply]
  refine (basis_dot j k u v).trans ?_
  by_cases h : (j,u) = (k,v) <;> simp only [delta,ite_eq_left,h,ite_false]

omit [Fintype R] in
theorem basis_spin (j : Fin B) (u : Local R) : Balanced (basis j u) := by
  rcases u with i|⟨r,i⟩
  · intro k s;simp [basis,diffSide,box]
  · intro k s
    have he : (fun p => basis j (.inr (r,i)) (k,.inr (s,p))) =
        (delta r s * delta j k / 4) • wave i := by
      funext p;simp [basis,slab,sheet];ring
    rw [he,dotProduct_smul,dotProduct_comm,wave_spin,smul_zero]

theorem distinct_modes : (spine B R)ᵀ * fibre B R = 0 := by
  ext x ⟨j,u⟩
  exact congrFun (spine_zero (basis_spin j u)) x

end Cells
end ConnectedDS
