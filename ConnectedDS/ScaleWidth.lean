module

public import ConnectedDS.JointScale
public import ConnectedDS.Sampling
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Real Filter Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Sizing

open Reader Input
variable {N y k n r q : ℕ}

variable {S : Scheme}
namespace Gauge
variable (g : Gauge N y k)
include g

theorem q_le (h : S.Rounded N) : S.q^8 ≤ y := by
  apply le_of_pow_le_pow_left₀ (by decide : 2001 ≠ 0) (Nat.zero_le _)
  rw [← pow_mul]
  exact (h.q_power g.pos.le (by decide)).trans g.upper

theorem width_le_log : √(log N) ≤ (y:ℝ)^2 := by
  have ht := Real.log_le_log (zero_lt_one.trans g.pos) g.hu
  rw [log_pow] at ht
  norm_num only [Nat.cast_ofNat] at ht
  apply Real.sqrt_le_iff.mpr
  refine ⟨sq_nonneg _,?_⟩
  have hb := g.high.le ((g.high.c 2001).mul g.high.self) ((g.high.dn 2).pow 2)
  linarith only [ht,hb,log_le_sub_one_of_pos g.high.pos]

theorem subwidth : (y:ℝ)^1980 ≤ width N := by
  rw [width,le_div_iff₀ (sqrt_pos.mpr (log_pos g.pos))]
  exact (mul_le_mul_of_nonneg_left g.width_le_log (g.high.up 1980).ge).trans
    ((g.high.le ((g.high.up 1980).mul (g.high.up 2)) (g.high.dn 2000)).trans g.hl)

theorem centers_width : (centres k:ℝ) ≤ width N :=
  le_trans (by exact_mod_cast g.small : (centres k:ℝ) ≤ (y:ℝ)^1501)
    ((g.high.le (g.high.up 1501) (g.high.dn 1980)).trans g.subwidth)

end Gauge

theorem enough_q (v : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ S : Scheme, S.Rounded N → v ≤ S.q := by
  filter_upwards [eventually_log_ge (4000000*(v+1:ℝ)),eventually_log_ge 2000000]
    with N he hl
  intro S h
  have hg : (0:ℝ) < S.g := by exact_mod_cast S.g_pos
  have hh : (v:ℝ) ≤ S.g := by
    linarith only [he,h.log_lower hl,log_le_sub_one_of_pos hg]
  exact le_trans (by exact_mod_cast hh : v ≤ S.g) S.g_le_q

end Sizing
end ConnectedDS
