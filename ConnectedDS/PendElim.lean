module

public import ConnectedDS.BlockKeep
public import ConnectedDS.Chains
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Filter
open scoped Classical
noncomputable section
namespace ConnectedDS

open PathPoly
variable {I : Type} [Fintype I] [DecidableEq I]

abbrev WithPaths (I : Type) := (I ⊕ I) ⊕ I

/-- The weighted graph with two pendant levels. -/
@[expose] def withPaths (A : Matrix I I ℝ) : Matrix (WithPaths I) (WithPaths I) ℝ :=
  fromBlocks (fromBlocks A 1 1 0) (fromRows 0 1) (fromCols 0 1) 0

@[expose] def levelZero (x : I → ℝ) : WithPaths I → ℝ := Sum.elim (Sum.elim x 0) 0

omit [Fintype I] in
theorem shift_withPaths (A : Matrix I I ℝ) (t : ℝ) :
    shift (withPaths A) t = pendant (shift A t) (t • 1) := by
  ext ((i|i)|i) ((j|j)|j) <;> simp [shift,withPaths,pendant,Matrix.one_apply]

@[expose] def atMiddle (D : Matrix I I ℝ) (t : ℝ) :=
  fromBlocks D (-1 : Matrix I I ℝ) (-1) ((t - t⁻¹) • (1 : Matrix I I ℝ))

@[expose] def removeLast (I : Type) [DecidableEq I] (t : ℝ) : Matrix I (I ⊕ I) ℝ :=
  fromCols 0 ((-t⁻¹) • (1 : Matrix I I ℝ))

theorem last_solution {t : ℝ} (ht : t ≠ 0) :
    (t • (1 : Matrix I I ℝ)) * removeLast I t = fromCols 0 (-1) := by
  rw [removeLast,mul_fromCols,Matrix.mul_zero,Matrix.smul_mul,Matrix.one_mul,
    smul_smul,mul_neg,mul_inv_cancel₀ ht,neg_smul,one_smul]

theorem last_complement (D : Matrix I I ℝ) (t : ℝ) :
    fromBlocks D (-1) (-1) (t • 1) - fromRows 0 (-1) * removeLast I t = atMiddle D t := by
  rw [removeLast, fromRows_mul_fromCols]
  ext (i|i) (j|j) <;> simp [atMiddle,Matrix.one_apply]
  split_ifs <;> ring

theorem middle_solution {t : ℝ} (ht : t ≠ 0) (hτ : ev t tau ≠ 0) :
    ((t-t⁻¹) • (1 : Matrix I I ℝ)) * ((-(t / ev t tau)) • (1 : Matrix I I ℝ)) = -1 := by
  have he : (t-t⁻¹) * (-(t / ev t tau)) = -1 := by
    simp only [tau,map_sub,map_one,map_pow,ev_X] at hτ ⊢
    field_simp
  rw [Matrix.smul_mul,Matrix.one_mul,smul_smul,he,neg_smul,one_smul]

theorem middle_complement (A : Matrix I I ℝ) {t : ℝ} (hτ : ev t tau ≠ 0) :
    shift A t - (-1 : Matrix I I ℝ) * ((-(t / ev t tau)) • (1 : Matrix I I ℝ)) =
      shift A (ev t U / ev t tau) := by
  have he : t - t / ev t tau = ev t U / ev t tau := by
    simp only [tau,U,map_mul,map_sub,map_one,map_pow,ev_X,ev_C,Int.cast_ofNat] at hτ ⊢
    field_simp
    ring
  rw [Matrix.neg_mul,Matrix.one_mul,neg_smul,neg_neg,shift,sub_right_comm,
    ← sub_smul,he]
  rfl

end ConnectedDS
