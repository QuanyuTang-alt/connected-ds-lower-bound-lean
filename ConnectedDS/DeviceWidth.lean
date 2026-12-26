module

public import ConnectedDS.ScaleWidth
public import ConnectedDS.DialClock
public import ConnectedDS.Instrument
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

open Reader.Dial Reader.Arms
variable {K : Type} [Fintype K] [DecidableEq K] {p : Spot K → ℕ}
set_option synthInstance.maxSize 4096

theorem reader_small (g : Gauge N y k) (c : Clock p (y:ℝ)) :
    (Fintype.card (Device p):ℝ) ≤ width N := by
  have h := g.high
  have he (l : Spot K) : (p l:ℝ) ≤ (y:ℝ)^1951 :=
    le_trans (by linarith only [c.high_size l]) (h.le
      (h.plus (h.up 1950) (h.up 1734)) (h.dn 1951))
  have hh := sum_le_sum (s := univ) (fun l _ => he l)
  rw [sum_const,card_univ,nsmul_eq_mul] at hh
  have hw := hh.trans (mul_le_mul_of_nonneg_right c.count (h.up 1951).ge)
  rw [device_order,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum]
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left c.few (by norm_num : (0:ℝ) ≤ 6)) hw)
    ((h.le (h.plus ((h.c 6).mul h.self) ((h.up 4).mul (h.up 1951))) (h.dn 1980)).trans g.subwidth)

@[expose] def allowance (v : ℕ) : ℝ := 3*v*10000000001+5

variable {v s w : ℕ} {S : Scheme}
theorem total_loss (g : Gauge N y k) (h : S.Rounded N) (hs : s ≤ v*S.r)
    (hw : (w:ℝ) ≤ width N) :
    ((4*centres k + 3*s + w:ℕ):ℝ) ≤ allowance v * width N := by
  have he : (s:ℝ) ≤ v*(S.r:ℝ) := by exact_mod_cast hs
  have hb := he.trans (mul_le_mul_of_nonneg_left (h.length_bounds g.pos).2 (Nat.cast_nonneg _))
  push_cast
  unfold allowance
  linarith only [hb,g.centers_width,hw]

end Sizing
end ConnectedDS
