module

public import ConnectedDS.Strip
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Filter Polynomial
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Strip
open PathPoly
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

theorem link_first (A : Matrix I I ℝ) (i : I) (j : Fin n) (k : I) :
    (A * (first I n)ᵀ) i (j,k) = if j.val = 0 then A i k else 0 := by
  by_cases hj : j.val = 0 <;> simp [Matrix.mul_apply,first,hj,Matrix.one_apply,eq_comm]

theorem split_adj (S : Strip I (n+1)) :
    S.adj.submatrix (splitHead I n) (splitHead I n) =
      fromBlocks (((S.data 0).1 : ℝ) • (1 : Matrix I I ℝ))
        (S.link 0 * (first I n)ᵀ) (S.link 0 * (first I n)ᵀ)ᵀ S.suffix.adj := by
  ext (i|⟨i,a⟩) (j|⟨j,b⟩)
  · simp [splitHead,adj]
  · simp [splitHead,adj,link_first,eq_comm]
  · simp [splitHead,adj,link_first,-transpose_mul]
  · simp [splitHead,adj,suffix]

@[expose] def upper (S : Strip I (n+1)) (t : ℝ) :=
  (-ev t T) • (S.link 0 * (first I n)ᵀ)

theorem split_mat (S : Strip I (n+1)) (t : ℝ) :
    (S.mat t).submatrix (splitHead I n) (splitHead I n) =
      fromBlocks (ev t (factor (S.data 0).1) • (1 : Matrix I I ℝ))
        (S.upper t) (S.upper t)ᵀ (S.suffix.mat t) := by
  let e := splitHead I n
  change ev t Y • (1 : Matrix (Fin (n+1) × I) (Fin (n+1) × I) ℝ).submatrix e e -
    ev t T • S.adj.submatrix e e = _
  rw [submatrix_one_equiv,split_adj]
  ext (i|i) (j|j) <;> simp [upper,mat,Matrix.one_apply,factor]
  split_ifs <;> ring

theorem schur_product (S : Strip I (n+1)) {t h : ℝ}
    (hc : compression (S.suffix.mat t) (first I n) = h • (1 : Matrix I I ℝ)) :
    S.upper t * (S.suffix.mat t)⁻¹ * (S.upper t)ᵀ =
      (((S.data 0).2 : ℝ) * (ev t T)^2 * h) • (1 : Matrix I I ℝ) := by
  unfold compression at hc
  simp only [upper,transpose_smul,transpose_mul,transpose_transpose,
    Matrix.smul_mul,Matrix.mul_smul]
  rw [Matrix.mul_assoc (S.link 0), ← Matrix.mul_assoc _ (first I n),
    Matrix.mul_assoc (S.link 0),hc,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    S.gram,smul_smul,smul_smul,smul_smul]
  congr 1
  ring

end Strip
end ConnectedDS
