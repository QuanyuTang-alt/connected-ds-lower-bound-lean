module

public import ConnectedDS.OffDiagonal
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

variable {U K L : Type} [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K]
    [Fintype L] [DecidableEq L] {p : L × K → ℕ} {α : L × K → ℝ}
    {f f' : L × K → U} {v : K → U} {n P b D g W : ℝ} {o : L}

variable {T R ρ η τ κ d : ℝ}

variable {F Q : Matrix K K ℝ} {z z' c : K → ℝ} {i : K} {S ξ A : ℝ}

@[expose] def cross (F : Matrix K K ℝ) (z z' : K → ℝ) (i : K) :=
  ∑ j ∈ univ.erase i, ∑ k ∈ univ.erase i, z' j * (F j k*z k)

@[expose] def combine (Q : Matrix K K ℝ) (i : K) (c : K → ℝ) :=
  Q i i + ∑ j ∈ univ.erase i, c j * Q i j

theorem expand_cancel (hs : Fᵀ = F) (hz : z i = 1) (hz' : z' i = 1) :
    z' ⬝ᵥ (F *ᵥ z) = F i i +
      (∑ j ∈ univ.erase i, (z j + z' j) * F i j) + cross F z z' i := by
  have hh (j : K) : (F *ᵥ z) j = F j i + ∑ k ∈ univ.erase i, F j k*z k := by
    rw [mulVec,dotProduct,← add_sum_erase univ _ (mem_univ i),hz,mul_one]
  rw [dotProduct,← add_sum_erase univ _ (mem_univ i),hz',one_mul,hh]
  simp_rw [hh,mul_add,add_mul,sum_add_distrib]
  have hx : ∑ j ∈ univ.erase i, z' j * F j i = ∑ j ∈ univ.erase i, z' j * F i j := by
    apply sum_congr rfl
    intro j _
    exact congrArg (z' j * ·) (congrArg (fun A : Matrix K K ℝ => A i j) hs)
  rw [hx]
  simp only [cross,mul_comm (z _),Finset.mul_sum]
  ring

theorem cross_le (h : NormBound F S) (z z' : K → ℝ) (i : K) :
    |cross F z z' i| ≤ tailSize i z' * (S*tailSize i z) := by
  unfold cross tailSize
  rw [Finset.sum_mul,Finset.mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  rw [Finset.mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro k _
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h j k) (abs_nonneg _)) (abs_nonneg _)

@[expose] def rescale (S : ℝ) (Q : Matrix K K ℝ) :=
  of fun i j => (if i = j then 1 else S) * Q i j

theorem approx_le (h : NormBound (F-rescale S Q) ξ) (hs : 1 ≤ S)
    (hξ : 0 ≤ ξ) (ha : NormBound Q A) :
    NormBound F (S*(A+ξ)) := by
  intro i j
  have hh := h i j
  rw [Matrix.sub_apply,rescale,of_apply] at hh
  have ht := abs_sub_abs_le_abs_sub (F i j) ((if i = j then 1 else S) * Q i j)
  rw [abs_mul,abs_of_nonneg (show 0 ≤ if i = j then 1 else S by split_ifs <;> linarith)] at ht
  linarith [mul_le_mul (show (if i = j then (1:ℝ) else S) ≤ S by split <;> linarith)
    (ha i j) (abs_nonneg _) (by linarith),mul_le_mul_of_nonneg_right hs hξ]

end Reader
end ConnectedDS
