module

public import ConnectedDS.PrimeWeight
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

public section
open Real Filter
namespace ConnectedDS

theorem half_le_log_two : 1 / 2 ≤ log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
  rw [log_inv] at h
  linarith

theorem log_two_le_one : log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem large_log_sqrt {x : ℝ} (hx : 2000000 ≤ x) :
    16 * log x ≤ √x := by
  have hp : 0 < x := by linarith
  have hl := Real.pow_div_factorial_le_exp (log x) (log_nonneg (by linarith)) 4
  rw [exp_log hp] at hl
  norm_num [Nat.factorial] at hl
  have h : (16 * log x)^2 ≤ x := by
    apply le_of_sq_le_sq _ hp.le
    nlinarith only [hl, mul_le_mul_of_nonneg_right hx hp.le]
  exact le_sqrt_of_sq_le h

/-- A convenient explicit version of the prime weight allowance. -/
theorem weight_lower {n : ℕ} (hn : 2000000 ≤ n) : (n : ℝ) / 4 ≤ primeWeight n := by
  have hx : (2000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have hu : (1 : ℝ) ≤ n := by linarith
  have hs : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr hu
  have hl := large_log_sqrt hx
  have he := mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg n)
  rw [Real.mul_self_sqrt hp.le] at he
  have ha : log ((n : ℝ) + 1) ≤ 2 * log n := by
    rw [← Nat.cast_ofNat (n := 2) (R := ℝ), ← Real.log_pow]
    exact log_le_log (by positivity) (by norm_num; nlinarith)
  have ht := Chebyshev.theta_ge n
  rw [Chebyshev.theta, Nat.floor_natCast] at ht
  refine le_trans ?_ ht
  linarith only [he, ha, mul_le_mul_of_nonneg_left half_le_log_two hp.le,
    mul_le_mul_of_nonneg_right hs (log_nonneg hu)]

end ConnectedDS
