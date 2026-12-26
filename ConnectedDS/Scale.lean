module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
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

/-- The total exponent available from each independent word. -/
@[expose] def scale (N : ℕ) : ℝ := N * √(log N)

@[expose] def window (N : ℕ) : ℝ := exp (scale N)

/-- Order of the number of letters before multiplication by a constant. -/
@[expose] def width (N : ℕ) : ℝ := N / √(log N)

theorem eventually_real_ge (c : ℝ) : ∀ᶠ N : ℕ in atTop, c ≤ N := by
  obtain ⟨M,h⟩ := exists_nat_gt c
  filter_upwards [eventually_ge_atTop M] with N hn
  exact h.le.trans (by exact_mod_cast hn)

theorem eventually_log_ge (c : ℝ) : ∀ᶠ N : ℕ in atTop, c ≤ log N := by
  filter_upwards [eventually_real_ge (exp c)] with N hn
  exact (le_log_iff_exp_le ((exp_pos _).trans_le hn)).mpr hn

theorem eventually_sqrt_log_ge (c : ℝ) : ∀ᶠ N : ℕ in atTop, c ≤ √(log N) := by
  filter_upwards [eventually_log_ge (c^2)] with N hn
  exact le_sqrt_of_sq_le hn

theorem width_mul_scale {N : ℕ} (hl : 0 < log N) :
    width N * scale N = (N : ℝ)^2 := by
  have hs := Real.sqrt_pos.mpr hl
  unfold width scale
  field_simp

theorem width_mul_log {N : ℕ} (hl : 0 < log N) :
    width N * log N = scale N := by
  have hs := Real.sqrt_pos.mpr hl
  unfold width scale
  field_simp
  rw [Real.sq_sqrt hl.le]

theorem width_ge_one {N : ℕ} (hn : (1 : ℝ) < N) : 1 ≤ width N := by
  have hl := log_pos hn
  rw [width, le_div_iff₀ (Real.sqrt_pos.mpr hl), one_mul]
  exact (sqrt_le_left (by positivity)).mpr (by nlinarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < N)])

theorem scale_ge {c : ℝ} {N : ℕ} (h : c ≤ √(log N)) : c * N ≤ scale N := by
  unfold scale
  rw [mul_comm c]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem window_pos (N : ℕ) : 0 < window N := exp_pos _

theorem eventually_window_ge (c : ℝ) : ∀ᶠ N : ℕ in atTop, c ≤ window N := by
  filter_upwards [eventually_real_ge c, eventually_sqrt_log_ge 1] with N hn hl
  have h := scale_ge hl
  unfold window
  linarith [Real.add_one_le_exp (scale N)]

theorem eventually_pow_window (d : ℕ) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ)^d ≤ window N := by
  filter_upwards [eventually_sqrt_log_ge d, eventually_real_ge 1] with N hs hn
  have hp : (0 : ℝ) < N := by linarith
  rw [window, ← log_le_iff_le_exp (by positivity), log_pow]
  exact le_trans (mul_le_mul_of_nonneg_left
    ((log_le_sub_one_of_pos hp).trans (sub_le_self _ zero_le_one)) (Nat.cast_nonneg d))
    (scale_ge hs)

end ConnectedDS
