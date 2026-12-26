module

public import ConnectedDS.WindowBudget
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Real Filter
open scoped Classical
noncomputable section
namespace ConnectedDS

variable {N m k p : ℕ}

theorem slice_bounds (hn : (1 : ℝ) < N) (hl : 1 ≤ √(log N)) :
    width N ≤ (sliceSize N : ℝ) ∧ (sliceSize N : ℝ) ≤ 2 * width N ∧
      (sliceSize N : ℝ) ≤ 2 * N := by
  have hu := width_ge_one hn
  have h : (sliceSize N : ℝ) ≤ 2 * width N :=
    (Nat.ceil_lt_add_one (zero_le_one.trans hu)).le.trans (by linarith)
  refine ⟨Nat.le_ceil _, h, h.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (div_le_self (Nat.cast_nonneg _) hl) (by norm_num)

/-- An interpolation grid covering all lists of the comparison family. -/
theorem grid_large (hn : (1 : ℝ) < N) (hl : 1 ≤ √(log N)) (hm : m ≤ N) (hk : k ≤ N) :
    2 ^ (m * (m + k)) < gridSize N ^ sliceSize N := by
  have h0 := log_pos hn
  have sw : 0 < scale N := mul_pos (by linarith) (Real.sqrt_pos.mpr h0)
  have hg : window N ^ 4 ≤ (gridSize N : ℝ) := Nat.le_ceil _
  have hp := lt_of_lt_of_le (pow_pos (window_pos N) _) hg
  have hlg := Real.log_le_log (pow_pos (window_pos N) _) hg
  rw [log_pow, window, log_exp] at hlg
  norm_num at hlg
  have hu := (slice_bounds hn hl).1
  have hlower := mul_le_mul hu hlg (by positivity) (Nat.cast_nonneg _)
  have hsq := width_mul_scale h0
  have hm' : ((m * (m+k) : ℕ) : ℝ) ≤ 2 * (N : ℝ)^2 := by
    have h : m * (m+k) ≤ N * (N+N) := by gcongr
    exact (Nat.cast_le (α := ℝ) |>.mpr h).trans_eq (by push_cast; ring)
  have hx : (2 : ℝ) ^ (m * (m+k)) < (gridSize N : ℝ) ^ sliceSize N := by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity), log_pow, log_pow]
    have hy := mul_le_mul_of_nonneg_left log_two_le_one (Nat.cast_nonneg (α := ℝ) (m*(m+k)))
    nlinarith only [hlower, hsq, hm', hy, sq_pos_of_pos (by linarith : (0 : ℝ) < N)]
  exact_mod_cast hx

theorem slice_prime_cost (hn : (1 : ℝ) < N) (hl : 1 ≤ √(log N)) (hp : 0 < p) (hpn : p ≤ N) :
    (p : ℝ) ^ sliceSize N ≤ window N ^ 2 := by
  have h : log p ≤ log N := log_le_log (by positivity) (by exact_mod_cast hpn)
  have hw := window_pos N
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow, window, log_exp]
  norm_num
  calc
    _ ≤ 2 * width N * log N := by
      have hu := (slice_bounds hn hl).2.1
      have : 0 ≤ log p := log_nonneg (by exact_mod_cast hp)
      exact mul_le_mul hu h this ((Nat.cast_nonneg _).trans hu)
    _ = _ := by rw [mul_assoc, width_mul_log (log_pos hn)]

theorem grid_degree {r : ℕ}
    (hn : (1 : ℝ) < N) (hl : 1 ≤ √(log N)) (hw : 2 ≤ window N)
    (hr : (r : ℝ) ≤ window N) (hc : 2 * (N : ℝ) ≤ window N) :
    ((r * (sliceSize N * gridSize N) : ℕ) : ℝ) ≤ window N ^ 7 := by
  push_cast
  have hs := (slice_bounds hn hl).2.2.trans hc
  have hg : (gridSize N : ℝ) ≤ window N ^ 5 := (ceil_power_bounds hw 4).2
  exact (mul_le_mul hr (mul_le_mul hs hg (Nat.cast_nonneg _) (window_pos _).le)
    (by positivity) (window_pos _).le).trans_eq (by ring)

end ConnectedDS
