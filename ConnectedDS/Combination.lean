module

public import ConnectedDS.Bilinear
public import ConnectedDS.Tuned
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

theorem line_error (h : NormBound (F-rescale S Q) ξ) (ha : NormBound Q A)
    (hA : 0 ≤ A) (hk : 0 < κ) (hξ : 0 ≤ ξ)
    (h1 : ∀ j, j ≠ i → |z j + z' j| ≤ 1)
    (h2 : ∀ j, j ≠ i → |S*(z j + z' j)-c j| ≤ 10*κ) :
    |(∑ j ∈ univ.erase i, (z j + z' j)*F i j) -
        ∑ j ∈ univ.erase i, c j * Q i j| ≤ Fintype.card K * (ξ+10*κ*A) := by
  have hh (j : K) (hj : j ∈ univ.erase i) :
      |(z j+z' j)*F i j-c j * Q i j| ≤ ξ+10*κ*A := by
    have hn := (mem_erase.mp hj).1
    have hw : |F i j - S * Q i j| ≤ ξ := by
      simpa [rescale,Ne.symm hn] using h i j
    rw [show (z j+z' j)*F i j-c j * Q i j =
      (z j+z' j)*(F i j-S * Q i j) + (S*(z j + z' j)-c j)*Q i j by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add ((mul_le_mul (h1 j hn) hw (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)) (mul_le_mul (h2 j hn) (ha _ _) (abs_nonneg _) (by positivity))
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ (univ.erase i)) (by positivity)

theorem combine_estimate (h : NormBound (F-rescale S Q) ξ) (ha : NormBound Q A)
    (hA : 0 ≤ A) (hk : 0 < κ) (ht : κ ≤ 1) (hξ : 0 ≤ ξ) (hs : 1 ≤ S)
    (hf : Fᵀ = F) (hz : z i = 1) (hz' : z' i = 1)
    (hc : z' ⬝ᵥ (F *ᵥ z) = 0)
    (h1 : ∀ j, j ≠ i → |z j + z' j| ≤ 1)
    (h2 : ∀ j, j ≠ i → |S*(z j + z' j)-c j| ≤ 10*κ)
    (hd : S * (tailSize i z' * tailSize i z) ≤ κ) :
    |combine Q i c| ≤ 20*((Fintype.card K:ℝ)+1)*(κ*A+ξ) := by
  have hl := line_error h ha hA hk hξ h1 h2
  have hh : |F i i-Q i i| ≤ ξ := by simpa [rescale] using h i i
  have hw : |cross F z z' i| ≤ κ*A+ξ := by
    apply (cross_le (approx_le h hs hξ ha) z z' i).trans
    linarith [mul_le_mul_of_nonneg_right hd (add_nonneg hA hξ),mul_le_mul_of_nonneg_right ht hξ]
  have hn : ξ + (Fintype.card K:ℝ)*(ξ+10*κ*A)+(κ*A+ξ) ≤
      20*((Fintype.card K:ℝ)+1)*(κ*A+ξ) := by
    linarith [mul_nonneg hk.le hA,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card K)) hξ,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card K)) (mul_nonneg hk.le hA)]
  apply le_trans _ hn
  rw [expand_cancel hf hz hz'] at hc
  rw [combine,abs_le]
  constructor <;> linarith only [hc,(abs_le.mp hl).1,(abs_le.mp hl).2,(abs_le.mp hh).1,
    (abs_le.mp hh).2,(abs_le.mp hw).1,(abs_le.mp hw).2]

end Reader
end ConnectedDS
