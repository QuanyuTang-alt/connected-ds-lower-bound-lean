module

public import ConnectedDS.InputScale
public import ConnectedDS.PowerBounds
public import Mathlib.Data.Nat.Log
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

/-- Two compatible integral scales, one for the reader and one for the input family. -/
structure Gauge (N y k : ℕ) : Prop where
  high : High (y:ℝ)
  low : y^2000 ≤ N
  upper : N ≤ y^2001
  big : 100 ≤ k
  cap : N ≤ radix k ^ 400
  floor : radix k ^ 399 ≤ y^1996
  small : centres k ≤ y^1501
  norm : reach k ≤ y^1006

set_option exponentiation.threshold 610 in
set_option maxRecDepth 8192 in
theorem binary_gauge {j : ℕ} (hh : 2000 ≤ j) (hn : N ≠ 0)
    (hl : j*2000 ≤ Nat.log 2 N) (hu : Nat.log 2 N < (j+1)*2000) :
    Gauge N (2^j) ((j+1)*5) := by
  have ht : N ≤ 2^((j+1)*2000) := (Nat.lt_pow_of_log_lt (by decide) hu).le
  have hp : ∀ a b : ℕ, a ≤ b → (2:ℕ)^a ≤ 2^b := fun _ _ => Nat.pow_le_pow_right (by decide)
  constructor
  · constructor
    have he : 10^180 ≤ (2:ℕ)^j := le_trans (by norm_num : 10^180 ≤ (2:ℕ)^600)
      (hp _ _ (by clear ht hn hl hu; omega))
    exact_mod_cast he
  · rw [← pow_mul];exact Nat.pow_le_of_le_log hn hl
  · rw [← pow_mul];exact ht.trans (hp _ _ (by clear ht hn hl hu; omega))
  · omega
  · rw [radix,← pow_mul]
    exact ht.trans (hp _ _ (by clear ht hn hl hu; omega))
  · rw [radix,← pow_mul,← pow_mul]
    exact hp _ _ (by clear ht hn hl hu; omega)
  · rw [centres,seed,radix,← pow_mul,show (32:ℕ) = 2^5 by decide,← pow_add,← pow_mul]
    exact hp _ _ (by clear ht hn hl hu; omega)
  · rw [reach,radix,← pow_mul,← pow_mul]
    exact hp _ _ (by clear ht hn hl hu; omega)

theorem log_eventually (b : ℕ) : ∀ᶠ N : ℕ in atTop, b ≤ Nat.log 2 N := by
  filter_upwards [eventually_ge_atTop ((2:ℕ)^b)] with N hn
  exact Nat.le_log_of_pow_le (by decide) hn

theorem eventually_gauge : ∀ᶠ N : ℕ in atTop, ∃ y k, Gauge N y k := by
  filter_upwards [log_eventually 4000000,eventually_ge_atTop 1] with N h hN
  exact ⟨_,_,binary_gauge (j := Nat.log 2 N / 2000) (by omega)
    (by omega) (by omega) (by omega)⟩

namespace Gauge
variable (g : Gauge N y k)
include g

theorem hl : (y:ℝ)^2000 ≤ N := by exact_mod_cast g.low
theorem hu : (N:ℝ) ≤ (y:ℝ)^2001 := by exact_mod_cast g.upper

theorem pos : (1:ℝ) < N := (g.high.lt (g.high.c 1) (g.high.dn 2000)).trans_le g.hl

theorem fits (hn : n ≤ N) (hc : (N:ℝ)-n ≤ N/100000) : Window n k := by
  refine ⟨g.big,g.floor.trans ?_,hn.trans g.cap⟩
  have hh := g.high.le ((g.high.c 2).mul (g.high.up 1996)) (g.high.dn 2000)
  have he : (y:ℝ)^1996 ≤ n := by linarith only [hh,g.hl,hc,Nat.cast_nonneg (α := ℝ) N]
  exact_mod_cast he

end Gauge

end Sizing
end ConnectedDS
