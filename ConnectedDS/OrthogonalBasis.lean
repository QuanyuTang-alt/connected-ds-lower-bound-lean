module

public import ConnectedDS.Clusters
public import Mathlib.Analysis.Matrix.Spectrum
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

/-- Spectral coordinates with a separate index type, so relabellings preserve
the names of all spectral positions. -/
structure Frame (M : Matrix V V ℝ) (I : Type) [Fintype I] [DecidableEq I] where
  U : Matrix V I ℝ
  val : I → ℝ
  orth : Uᵀ * U = 1
  full : U * Uᵀ = 1
  act : M * U = U * diagonal val

theorem Binary.herm (a : Binary M) : M.IsHermitian := by
  ext i j
  simpa using a.symm j i

@[expose] def canonical (h : M.IsHermitian) : Frame M V where
  U := h.eigenvectorUnitary
  val := h.eigenvalues
  orth := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_star_mul_self h.eigenvectorUnitary
  full := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_mul_star_self h.eigenvectorUnitary
  act := by
    ext i j
    rw [Matrix.mul_diagonal,mul_comm]
    exact congrFun (h.mulVec_eigenvectorBasis j) i

namespace Frame
variable (D : Frame M I)

@[expose] def vec (k : I) : V → ℝ := D.Uᵀ k
@[expose] def coef (x : V → ℝ) (k : I) := D.vec k ⬝ᵥ x
@[expose] def block (f : I → ℝ) := D.U * diagonal f * D.Uᵀ

theorem block_apply (f : I → ℝ) (i j : V) :
    D.block f i j = ∑ k, f k * D.vec k i * D.vec k j := by
  simp only [block,Matrix.mul_apply,vec,transpose_apply]
  simp [diagonal_apply,mul_comm]

theorem repr : M = D.block D.val := by
  rw [block,← D.act,Matrix.mul_assoc,D.full,Matrix.mul_one]

theorem block_one : D.block (fun _ => 1) = 1 := by
  rw [block,diagonal_one,Matrix.mul_one,D.full]

theorem block_mul (f g : I → ℝ) :
    D.block f * D.block g = D.block (fun i => f i * g i) := by
  unfold block
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ D.Uᵀ, ← Matrix.mul_assoc D.Uᵀ D.U,D.orth,
    Matrix.one_mul,← Matrix.mul_assoc, Matrix.mul_assoc _ (diagonal f), diagonal_mul_diagonal]

theorem block_pow (d : ℕ) : M^d = D.block (fun k => D.val k ^ d) := by
  induction d with
  | zero => simp only [pow_zero,D.block_one]
  | succ d ih =>
    rw [pow_succ,ih]
    refine (congrArg (D.block (fun k => D.val k^d) * ·) D.repr).trans ?_
    rw [D.block_mul]; simp only [pow_succ]

theorem eigen (k : I) : M *ᵥ D.vec k = D.val k • D.vec k := by
  funext i
  have h := congrArg (fun A : Matrix V I ℝ => A i k) D.act
  change (M * D.U) i k = (D.U * diagonal D.val) i k at h
  rw [Matrix.mul_diagonal,mul_comm] at h
  exact h

theorem ortho (k l : I) :
    D.vec k ⬝ᵥ D.vec l = if k = l then 1 else 0 := by
  change (D.Uᵀ * D.U) k l = _
  rw [D.orth,Matrix.one_apply]

theorem norm_one (k : I) : ∑ i, (D.vec k i)^2 = 1 := by
  simpa [dotProduct,sq] using D.ortho k k

theorem row_one (i : V) : ∑ k, (D.vec k i)^2 = 1 := by
  simpa [block_apply,sq] using congrArg (fun A : Matrix V V ℝ => A i i) D.block_one

theorem form (x y : V → ℝ) (f : I → ℝ) :
    x ⬝ᵥ (D.block f *ᵥ y) = ∑ k, f k * D.coef x k * D.coef y k := by
  rw [block,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose]
  change D.coef x ⬝ᵥ (diagonal f *ᵥ D.coef y) = _
  rw [dotProduct]
  apply sum_congr rfl
  intro k _
  rw [mulVec_diagonal]
  ring

theorem parseval (x : V → ℝ) : ∑ k, D.coef x k ^ 2 = x ⬝ᵥ x := by
  simpa [block_one,sq] using (D.form x x (fun _ => 1)).symm

theorem quad (x : V → ℝ) : x ⬝ᵥ (M *ᵥ x) = ∑ k, D.val k * D.coef x k ^ 2 := by
  simpa only [sq,← mul_assoc,D.repr] using D.form x x D.val

end Frame

end Reader
end ConnectedDS
