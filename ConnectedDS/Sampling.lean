module

public import ConnectedDS.SchemeSize
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Real Filter
open scoped Classical
noncomputable section
namespace ConnectedDS

theorem width_small {N : ℕ} {x : ℝ} (hl : 0 < log N) (h : x ≤ √(log N)) :
    x * width N ≤ N := by
  rw [width,← mul_div_assoc,div_le_iff₀ (sqrt_pos.mpr hl),mul_comm x]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem eventually_width_small (c : ℝ) : ∀ᶠ N : ℕ in atTop, c * width N ≤ N := by
  filter_upwards [eventually_log_ge 1,eventually_sqrt_log_ge c] with N hl hs
  exact width_small (by linarith) hs

namespace Scheme
variable {S : Scheme} {N k : ℕ}

theorem Rounded.growth (h : S.Rounded N) (hn : (1 : ℝ) < N)
    (hl : 2000000 ≤ log N) :
    400 * scale N ≤ (S.r : ℝ) * log S.g := by
  have he := h.log_lower hl
  have hu := width_ge_one hn
  have h0 : 0 ≤ width N := by linarith
  have ha : 0 ≤ log S.g := log_nonneg (by exact_mod_cast S.g_pos)
  rw [← width_mul_log (log_pos hn)]
  linarith only [mul_le_mul_of_nonneg_right (h.length_bounds hn).1 ha,
    mul_le_mul_of_nonneg_left he h0, mul_nonneg h0 ha]

theorem Rounded.B_pos (h : S.Rounded N) (hn : (1 : ℝ) < N) : 0 < S.B := by
  have hs := (h.length_bounds hn).1
  have hu := width_ge_one hn
  by_contra! he
  rw [r, Nat.eq_zero_of_le_zero he, mul_zero, Nat.cast_zero] at hs
  linarith

theorem Rounded.adequate (h : S.Rounded N) (hn : 256 ≤ N) (hl : 11000000 ≤ log N)
    (hs : 10000000000000 * width N ≤ N)
    (hk : 2 * (listFactor k : ℝ) ≤ √(log N)) (hw : 1 ≤ window N) : S.Adequate N k := by
  have hn' : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hq := h.q_width hn'
  have hu := width_ge_one hn'
  have h2 : 2 * S.q ≤ N := by
    have h3 : 2 * (S.q : ℝ) ≤ N := by linarith
    exact_mod_cast h3
  refine ⟨hn,h.alphabet hl,(Nat.mul_le_mul_left 2 S.g_le_q).trans h2,
    S.L_le_q.trans (by omega),?_,h.growth hn' (by linarith),hk,hw⟩
  have hr : 600 * (S.r : ℝ) + 200 ≤ N := by
    linarith only [(h.length_bounds hn').2,hs,hu]
  have hr' : 600 * S.r + 200 ≤ N := by exact_mod_cast hr
  have := S.n_le
  omega

theorem eventually_adequate (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ S : Scheme, S.Rounded N → S.Adequate N k := by
  filter_upwards [eventually_ge_atTop 256, eventually_log_ge 11000000,
    eventually_width_small 10000000000000, eventually_sqrt_log_ge (2*(listFactor k : ℝ)),
    eventually_window_ge 1] with N hn hl hs hk hw
  exact fun _ h => h.adequate hn hl hs hk hw

/-- Sampling both lists independently gives the required loss for all
core and attachment sizes. -/
theorem eventual_words (K : Type) [Fintype K] :
    ∀ᶠ N : ℕ in atTop, ∀ S : Scheme, S.Rounded N →
    ∀ U : S.Values, ∀ m L : ℕ, m ≤ N → L ≤ N →
    let s := poleSample S.pole (fun z : ↥U.values => z.val)
    ∃ d H ε, s.Bound d H ∧ 0 ≤ ε ∧
      Fintype.card K * ε ≤ exp (-1 * N * √(log N)) ∧ Sample.Separates K s m L d H ε := by
  filter_upwards [eventually_adequate (Fintype.card K),eventually_wordBudget (Fintype.card K)]
    with N ha hb
  intro S h U m L hm hl
  obtain ⟨p,hp⟩ := S.adequate_data (ha S h) U
  exact hp.separates hb hm hl

end Scheme
end ConnectedDS
