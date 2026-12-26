module

public import ConnectedDS.DivisorCount
public import ConnectedDS.RareDivisors
public import ConnectedDS.Scale
public import ConnectedDS.WeightBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Real Filter Polynomial Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

variable {N p d : ℕ} [Fact p.Prime] {α : Type} [Fintype α]

omit [Fact p.Prime] in
theorem divisor_cost (c : ℕ) {N : ℕ} (hs : 2 * (c : ℝ) ≤ √(log N))
    {d : ℕ} (hd : d ≤ c * N) : (4 : ℝ)^d ≤ window N := by
  have h : log 4 ≤ 2 := by
    have ht := log_pow 2 2
    norm_num at ht
    linarith [log_two_le_one]
  rw [window, ← log_le_iff_le_exp (by positivity), log_pow]
  have hl : (d : ℝ) ≤ c * (N : ℝ) := by exact_mod_cast hd
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg d), hl, scale_ge hs]

theorem rare_pairs {f g : α → ℤ[X]} (c : ℕ)
    (hn : 1 ≤ window N) (hs : 2 * (c : ℝ) ≤ √(log N))
    (hα : window N^100 ≤ (Fintype.card α : ℝ))
    (hf : ∀ i, (Affine.red p (f i)).Monic) (hg : ∀ i, (Affine.red p (g i)).Monic)
    (hi : Function.Injective (fun i => (Affine.red p (f i), Affine.red p (g i)))) :
    RareDivisors (fun i => f i * g i) p (c * N) (1 / window N^6) := by
  have hw := window_pos N
  refine ⟨by positivity, fun i => ?_, fun t ht hd => ?_⟩
  · rw [map_mul]
    exact ((hf i).mul (hg i)).ne_zero
  · simp only [map_mul]
    have hc := divisor_pairs_bound hf hg hi ht
    have hb := Nat.cast_le (α := ℝ) |>.mpr hc
    rw [Nat.cast_pow, Nat.cast_ofNat] at hb
    refine (hb.trans (divisor_cost c hs hd)).trans ?_
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
    exact le_trans (by rw [← pow_succ']; exact pow_le_pow_right₀ hn (by decide)) hα

end ConnectedDS
