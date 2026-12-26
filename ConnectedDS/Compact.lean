module

public import ConnectedDS.Assigned
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Real
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Reader

namespace Compact

set_option linter.unusedSectionVars false

variable {H : Type} [Fintype H] [DecidableEq H] {p : H → ℕ}

@[expose] def dup (p : H → ℕ) : Matrix (Cloud p) H ℝ :=
  (1 : Matrix H H ℝ).submatrix Sigma.fst id

@[expose] def roots (p : H → ℕ) := diagonal fun i => √(p i:ℝ)

@[expose] def sizes (p : H → ℕ) := diagonal fun i => (p i:ℝ)

@[expose] def normalized (p : H → ℕ) := dup p * diagonal (fun i => (√(p i:ℝ))⁻¹)

theorem roots_sq (p : H → ℕ) : roots p * roots p = sizes p := by
  simp [roots,sizes,diagonal_mul_diagonal,Real.mul_self_sqrt]

theorem dup_outer (p : H → ℕ) :
    dup p * (dup p)ᵀ = (1 : Matrix H H ℝ).submatrix (Sigma.fst : Cloud p → H) Sigma.fst := by
  rw [dup,transpose_submatrix,transpose_one,← submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.one_mul]

theorem dup_inner (p : H → ℕ) : (dup p)ᵀ * dup p = sizes p := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_sigma]
  simp [dup,sizes,Matrix.one_apply,diagonal_apply,eq_comm]
  split <;> simp_all

theorem normal_orth (h : ∀ i, 0 < p i) : (normalized p)ᵀ * normalized p = 1 := by
  have hp (i : H) : 0 < √(p i:ℝ) := by have := h i;positivity
  rw [normalized,transpose_mul,diagonal_transpose,Matrix.mul_assoc,← Matrix.mul_assoc (dup p)ᵀ,
    dup_inner,← roots_sq,roots]
  simp only [diagonal_mul_diagonal]
  rw [← diagonal_one]
  congr 1
  funext i
  have := hp i
  field_simp

theorem normal_cast (h : ∀ i, 0 < p i) : normalized p * roots p = dup p := by
  have hp (i : H) : 0 < √(p i:ℝ) := by have := h i;positivity
  rw [normalized,roots,Matrix.mul_assoc,diagonal_mul_diagonal]
  simp [fun i => (hp i).ne']

theorem normal_outer (h : ∀ i, 0 < p i) :
    normalized p * sizes p * (normalized p)ᵀ =
      (1 : Matrix H H ℝ).submatrix (Sigma.fst : Cloud p → H) Sigma.fst := by
  rw [← dup_outer,← roots_sq,← Matrix.mul_assoc,normal_cast h,Matrix.mul_assoc,
    ← show (roots p)ᵀ = roots p from diagonal_transpose _,← transpose_mul,normal_cast h]

variable {U : Type} [Fintype U] [DecidableEq U]

@[expose] def extend (U : Type) [DecidableEq U] (p : H → ℕ) :
    Matrix (Space U p) (U ⊕ H) ℝ := fromBlocks 1 0 0 (normalized p)

@[expose] def reduced (p : H → ℕ) (B : Matrix U U ℝ) (A : Matrix U H ℝ) :=
  fromBlocks B (A * roots p) (roots p * Aᵀ) (sizes p)

theorem orth (U : Type) [Fintype U] [DecidableEq U] (h : ∀ i, 0 < p i) :
    (extend U p)ᵀ * extend U p = 1 := by
  simp [extend,fromBlocks_transpose,fromBlocks_multiply,normal_orth h,← fromBlocks_one]

theorem representation (h : ∀ i, 0 < p i) (B : Matrix U U ℝ) (A : Matrix U H ℝ) :
    plug p B A = extend U p * reduced p B A * (extend U p)ᵀ := by
  have top : A * roots p * (normalized p)ᵀ = A.submatrix id (Sigma.fst : Cloud p → H) := by
    rw [Matrix.mul_assoc,← show (roots p)ᵀ = roots p from diagonal_transpose _,← transpose_mul,
      normal_cast h,dup,transpose_submatrix,transpose_one]
    simpa using (submatrix_mul A (1 : Matrix H H ℝ) id id
      (Sigma.fst : Cloud p → H) Function.bijective_id).symm
  have bot : normalized p * (roots p * Aᵀ) = Aᵀ.submatrix (Sigma.fst : Cloud p → H) id := by
    rw [← Matrix.mul_assoc,normal_cast h,dup]
    simpa using (submatrix_mul (1 : Matrix H H ℝ) Aᵀ (Sigma.fst : Cloud p → H)
      id id Function.bijective_id).symm
  simp [extend,reduced,plug,fromBlocks_multiply,fromBlocks_transpose,normal_outer h,top,bot]

end Compact

end Reader
end ConnectedDS
