module

public import ConnectedDS.Rayleigh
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

set_option linter.unusedSectionVars false

variable {V J I : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  [Fintype I] [DecidableEq I]

variable {M : Matrix V V ℝ}

namespace Frame
variable (D : Frame M I)

include D in
theorem sym : Mᵀ = M := by
  refine (congrArg Matrix.transpose D.repr).trans (Eq.trans ?_ D.repr.symm)
  rw [block,transpose_mul,transpose_mul,transpose_transpose,diagonal_transpose,Matrix.mul_assoc]

theorem coef_apply (x : V → ℝ) (k : I) :
    D.coef (M *ᵥ x) k = D.val k * D.coef x k := by
  rw [coef,dotProduct_mulVec,← mulVec_transpose,D.sym,D.eigen,smul_dotProduct,smul_eq_mul]
  rfl

theorem residual (x : V → ℝ) (t : ℝ) :
    (M *ᵥ x - t • x) ⬝ᵥ (M *ᵥ x - t • x) =
      ∑ k, (D.val k - t)^2 * D.coef x k ^ 2 := by
  rw [← D.parseval]
  apply sum_congr rfl
  intro k _
  have he : D.coef (M *ᵥ x - t • x) k = D.coef (M *ᵥ x) k - t * D.coef x k := by
    simp only [coef,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  rw [he,D.coef_apply,← sub_mul,mul_pow]

theorem near (x : V → ℝ) (t d : ℝ)
    (hd : 0 ≤ d) (hx : (M *ᵥ x - t • x) ⬝ᵥ (M *ᵥ x - t • x) < d^2 * (x ⬝ᵥ x)) :
    ∃ i, |D.val i - t| < d := by
  rw [D.residual,← D.parseval x,Finset.mul_sum] at hx
  by_contra! hn
  apply hx.not_ge
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa using pow_le_pow_left₀ hd (hn i) 2

theorem peak (x : V → ℝ) {T : ℝ}
    (h : T * (x ⬝ᵥ x) < x ⬝ᵥ (M *ᵥ x)) :
    ∃ i, T < D.val i := by
  rw [D.quad,← D.parseval x,Finset.mul_sum] at h
  by_contra! hn
  exact h.not_ge (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hn i) (sq_nonneg _))

theorem unit (i : I) : D.vec i ⬝ᵥ D.vec i = 1 := by simp [D.ortho]

theorem at_vec (i : I) : D.vec i ⬝ᵥ (M *ᵥ D.vec i) = D.val i := by
  rw [D.eigen,dotProduct_smul,D.unit,smul_eq_mul,mul_one]

theorem entry (i j : V) : M i j = ∑ k, D.val k * D.vec k i * D.vec k j :=
  (congrArg (fun A : Matrix V V ℝ => A i j) D.repr).trans (D.block_apply _ i j)

theorem diag (i : V) : M i i = ∑ k, D.val k * D.vec k i ^ 2 := by
  simpa only [sq,← mul_assoc] using D.entry i i

theorem square (i : V) : ∑ j, M i j ^ 2 = ∑ k, D.val k ^ 2 * D.vec k i ^ 2 := by
  have he : ∑ j, M i j ^ 2 = (M ^ 2) i i := by
    rw [sq,Matrix.mul_apply]
    apply sum_congr rfl
    intro j _
    have ht := congrArg (fun A : Matrix V V ℝ => A i j) D.sym
    change M j i = M i j at ht
    rw [ht,sq]
  refine he.trans ((congrArg (fun A : Matrix V V ℝ => A i i) (D.block_pow 2)).trans ?_)
  simp only [block_apply,sq,mul_assoc]

end Frame

end Reader
end ConnectedDS
