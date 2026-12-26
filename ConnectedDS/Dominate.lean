module

public import ConnectedDS.EigenTests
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

variable {F : Matrix V J ℝ} {Z : ℝ} (D : Frame M I)

theorem gram_sym (F : Matrix V J ℝ) : (gram F)ᵀ = gram F := by
  rw [gram,transpose_mul,transpose_transpose]

theorem Support.comm (h : Support M F Z) : gram F * M = M ∧ M * gram F = M := by
  obtain ⟨A,he,_⟩ := h.factor
  rw [he,gram]
  constructor
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc F Fᵀ,h.orth,Matrix.mul_one]
  · rw [← Matrix.mul_assoc,Matrix.mul_assoc _ Fᵀ F,h.orth,Matrix.mul_one]

theorem Support.fixed (h : Support M F Z) {k : I} (hk : D.val k ≠ 0) :
    gram F *ᵥ D.vec k = D.vec k := by
  have he : D.val k • (gram F *ᵥ D.vec k) = D.val k • D.vec k := by
    rw [← mulVec_smul,← D.eigen,mulVec_mulVec,h.comm.1]
  exact smul_right_injective _ hk he

theorem Support.energy (h : Support M F Z) (x : V → ℝ) :
    ∑ k, D.coef (gram F *ᵥ x) k ^ 2 = x ⬝ᵥ (gram F *ᵥ x) := by
  have hh : gram F * gram F = gram F := by
    rw [gram,← Matrix.mul_assoc,Matrix.mul_assoc F Fᵀ,h.orth,Matrix.mul_one]
  rw [D.parseval,dotProduct_mulVec,← mulVec_transpose,gram_sym,mulVec_mulVec,hh,dotProduct_comm]

theorem Support.major (h : Support M F Z) (x : V → ℝ) (o : I) (f : I → ℝ)
    {L R : ℝ} (hl : 0 ≤ L) (hr : 0 ≤ R)
    (hz : ∀ k, D.val k = 0 → f k = 0)
    (hm : ∀ k, f k ≤ L + if k = o then R else 0) :
    ∑ k, f k * D.coef x k ^ 2 ≤ L * (x ⬝ᵥ (gram F *ᵥ x)) + R * D.coef x o ^ 2 := by
  rw [← h.energy D x,Finset.mul_sum,show R * D.coef x o ^ 2 =
    ∑ k, (if k = o then R else 0) * D.coef x k ^ 2 by simp [ite_mul],← sum_add_distrib]
  apply sum_le_sum
  intro k _
  by_cases hd : D.val k = 0
  · rw [hz k hd,zero_mul]
    exact add_nonneg (mul_nonneg hl (sq_nonneg _))
      (mul_nonneg (ite_nonneg hr le_rfl) (sq_nonneg _))
  have he : D.coef (gram F *ᵥ x) k = D.coef x k := by
    rw [Frame.coef,dotProduct_mulVec,← mulVec_transpose,gram_sym,h.fixed D hd]
    rfl
  rw [he,← add_mul]
  exact mul_le_mul_of_nonneg_right (hm k) (sq_nonneg _)

theorem Support.major_diag (h : Support M F Z) (i : V) (o : I) (f : I → ℝ)
    {L R : ℝ} (hl : 0 ≤ L) (hr : 0 ≤ R)
    (hz : ∀ k, D.val k = 0 → f k = 0)
    (hm : ∀ k, f k ≤ L + if k = o then R else 0) :
    ∑ k, f k * D.vec k i ^ 2 ≤ L * gram F i i + R * D.vec o i ^ 2 := by
  simpa [Frame.coef] using h.major D (Pi.single i 1) o f hl hr hz hm

end Reader
end ConnectedDS
