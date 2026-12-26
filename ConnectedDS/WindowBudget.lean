module

public import ConnectedDS.WeightBound
public import ConnectedDS.Scale
public import ConnectedDS.AffineSlice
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

/-- Rounding parameters for polynomial interpolation, the dimension
threshold and the prime cutoff. -/
@[expose] def sliceSize (N : ℕ) := ⌈width N⌉₊
@[expose] def gridSize (N : ℕ) := ⌈window N ^ 4⌉₊
@[expose] def primeCutoff (N : ℕ) := ⌈window N ^ 12⌉₊

theorem ceil_power_bounds {x : ℝ} (h : 2 ≤ x) (d : ℕ) :
    x^d ≤ (⌈x^d⌉₊ : ℝ) ∧ (⌈x^d⌉₊ : ℝ) ≤ x^(d+1) := by
  have hu : 1 ≤ x := by linarith
  refine ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (pow_nonneg (zero_le_one.trans hu) d)).le.trans ?_⟩
  rw [pow_succ]
  nlinarith [one_le_pow₀ (n := d) hu]

theorem window_budget {N m d B : ℕ} {H : ℝ}
    (hw : 2000000 ≤ window N)
    (hm : log ((m : ℝ) + 1) ≤ window N) (hd : (d : ℝ) ≤ window N ^ 7)
    (hb : window N ^ 24 ≤ B) (hu : 1 ≤ H) (hh : log H ≤ window N) :
    AffineBudget m d (primeCutoff N) B H (1 / window N ^ 2) := by
  let W := window N
  have h1 : 1 ≤ W := by unfold W; linarith
  have h4 : 4 ≤ W := by unfold W; linarith
  have h2 : 2 ≤ W := by linarith
  have h0 : 0 < W := window_pos _
  have hP : W^12 ≤ (primeCutoff N : ℝ) ∧ (primeCutoff N : ℝ) ≤ W^13 :=
    ceil_power_bounds h2 12
  have hlarge : 2000000 ≤ primeCutoff N := by
    have h : (2000000 : ℝ) ≤ primeCutoff N :=
      hw.trans ((le_self_pow₀ h1 (by decide : (12 : ℕ) ≠ 0)).trans hP.1)
    exact_mod_cast h
  have wt := weight_lower hlarge
  have wlow : W^11 ≤ primeWeight (primeCutoff N) := by
    refine le_trans ((le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr ?_) wt
    exact (mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ W^11)).trans hP.1
  refine ⟨by omega, lt_of_lt_of_le (pow_pos h0 _) wlow, hu, one_div_nonneg.mpr (sq_nonneg _),
    ?_, ?_⟩
  · calc
      _ ≤ W + W^7 * W := add_le_add hm (mul_le_mul hd hh (log_nonneg hu) (by positivity))
      _ ≤ W^9 := by
        have h8 : W ≤ W^8 := le_self_pow₀ h1 (by decide)
        linarith only [h8, mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ W^8)]
      _ = 1 / W^2 * W^11 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left wlow (by positivity : 0 ≤ 1 / W^2)
  · push_cast
    calc
      _ ≤ W^7 * (W^13 + 1) := mul_le_mul hd (add_le_add hP.2 le_rfl) (by positivity) (by positivity)
      _ ≤ W^7 * W^14 := by
        have hx : 1 ≤ W^13 := one_le_pow₀ h1
        gcongr
        linarith only [hx, mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ W^13)]
      _ ≤ W^22 := by rw [← pow_add]; exact pow_le_pow_right₀ h1 (by decide)
      _ = 1 / W^2 * W^24 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1 / W^2)

end ConnectedDS
