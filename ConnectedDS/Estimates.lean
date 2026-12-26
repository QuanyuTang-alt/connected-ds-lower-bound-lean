module

public import ConnectedDS.Counting
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

public section
open Filter Real
namespace ConnectedDS

private theorem cast_pairs {n : ℕ} (hn : 1 ≤ n) :
    2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  have h := congrArg (fun t : ℕ => (t : ℝ)) (Nat.two_mul_choose_two n)
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hn, Nat.cast_one] using h

/-- The number of pairs lost when passing to a core of order n. -/
theorem lost_pairs {n N : ℕ} (hn : 1 ≤ n) (hle : n ≤ N) :
    (N.choose 2 : ℝ) - (n.choose 2 : ℝ) ≤ (N : ℝ) * ((N : ℝ) - n) := by
  have hs : (0 : ℝ) ≤ N - (n : ℝ) := sub_nonneg.mpr (by exact_mod_cast hle)
  nlinarith only [cast_pairs hn, cast_pairs (hn.trans hle), hs, sq_nonneg ((N : ℝ) - n)]

/-- An explicit constant works in the last logarithmic estimate.
This avoids an implicit uniformity assumption in the asymptotic notation. -/
theorem log_allowance {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) (hy : 1 ≤ log y) :
    x * log x ^ 3 * √(log y) ≤ 24 * y ^ 2 := by
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := hx'.trans_le hxy
  have ha := log_nonneg hx
  have hb : 0 ≤ log y := by linarith
  have hs : √(log y) ≤ log y := (sqrt_le_left hb).mpr (by nlinarith)
  have hp := Real.pow_div_factorial_le_exp (log y) hb 4
  rw [exp_log hy'] at hp
  norm_num [Nat.factorial] at hp
  have h4 : log y ^ 4 ≤ 24 * y := by linarith
  have lm := Real.log_le_log hx' hxy
  calc
    _ ≤ y * log y ^ 3 * log y := by gcongr
    _ = y * log y ^ 4 := by ring
    _ ≤ y * (24 * y) := mul_le_mul_of_nonneg_left h4 hy'.le
    _ = _ := by ring

/-- Cost of the lost vertices, the core count error, and discarding half
the candidates. The constants are independent of the final order. -/
theorem exponent_bound {n N : ℕ} {A B : ℝ}
    (hn : 1 ≤ n) (hle : n ≤ N) (hlog : 1 ≤ log N) (hB : 0 ≤ B)
    (hsize : (N : ℝ) - n ≤ A * N / √(log N)) :
    (N.choose 2 : ℝ) - (A + 24 * B + 1) * (N : ℝ)^2 / √(log N) ≤
      (n.choose 2 : ℝ) - B * n * log n ^ 3 - 1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hle' : (n : ℝ) ≤ N := by exact_mod_cast hle
  have hN := hn'.trans hle'
  have hNp : (0 : ℝ) < N := by linarith
  have hl : 0 < log N := by linarith
  have hs := Real.sqrt_pos.mpr hl
  have hs' : √(log N) ≤ log N := (sqrt_le_left hl.le).mpr (by nlinarith)
  have hunit : √(log N) ≤ (N : ℝ)^2 := by
    nlinarith [Real.log_le_sub_one_of_pos hNp]
  have hp := mul_le_mul_of_nonneg_right (lost_pairs hn hle) hs.le
  have hq := mul_le_mul_of_nonneg_left ((le_div_iff₀ hs).mp hsize) hNp.le
  have hr := mul_le_mul_of_nonneg_left (log_allowance hn' hle' hlog) hB
  rw [sub_le_comm, le_div_iff₀ hs]
  linarith only [hp, hq, hr, hunit]

/-- From a large core family and the loss of at most half its members to
the desired numerical lower bound at a given order. -/
theorem lower_of_survivors {n N : ℕ} {A B : ℝ} {m : ℕ}
    (hn : 1 ≤ n) (hle : n ≤ N) (hlog : 1 ≤ log N) (hB : 0 ≤ B)
    (hsize : (N : ℝ) - n ≤ A * N / √(log N))
    (hcore : (2 : ℝ) ^ ((n.choose 2 : ℝ) - B * n * log n ^ 3) ≤ m)
    (hsurvive : m ≤ 2 * connectedCount N) :
    (2 : ℝ) ^ ((N.choose 2 : ℝ) - (A + 24 * B + 1) * (N : ℝ)^2 / √(log N)) ≤
      (connectedCount N : ℝ) := by
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (exponent_bound hn hle hlog hB hsize)).trans ?_
  rw [Real.rpow_sub_one (by norm_num : (2 : ℝ) ≠ 0)]
  have hm : (m : ℝ) ≤ 2 * (connectedCount N : ℝ) := by exact_mod_cast hsurvive
  linarith

end ConnectedDS
