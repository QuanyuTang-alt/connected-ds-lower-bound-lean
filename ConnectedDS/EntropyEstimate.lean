module

public import ConnectedDS.CostBounds
public import ConnectedDS.TrialEstimate
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Filter Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

open Cells
namespace Scheme
variable {S : Scheme} {K R D W : Type} {d : ℕ}

open Real
set_option synthInstance.maxSize 1024
variable {N : ℕ}

theorem entropy_bound {n d q : ℕ} (hn : 1 < (N:ℝ)) (hs : n+1 ≤ N) (hd : d ≤ q^7)
    (hq : 2 ≤ q) (hp : q^30 ≤ N) : (((n+1) ^ d^2 : ℕ):ℝ) ≤ exp N := by
  have hn' : (0:ℝ) < N := by linarith
  have hs' : ((n+1:ℕ) : ℝ) ≤ N := by exact_mod_cast hs
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have ha : (d:ℝ) ≤ (q:ℝ)^7 := by exact_mod_cast hd
  have hb : (q:ℝ)^15 ≤ √N := le_sqrt_of_sq_le (by rw [← pow_mul];exact_mod_cast hp)
  have hc : 2*(d:ℝ)^2 ≤ √N := calc
    _ ≤ (q:ℝ)*((q:ℝ)^7)^2 := by gcongr
    _ = (q:ℝ)^15 := by ring
    _ ≤ _ := hb
  have hl : log ((n+1:ℕ):ℝ) ≤ 2*√N := by
    have he := Real.log_le_log (by positivity) hs'
    have hu := Real.log_le_sub_one_of_pos (sqrt_pos.mpr hn')
    rw [log_sqrt hn'.le] at hu
    linarith
  rw [Nat.cast_pow,← log_le_iff_le_exp (by positivity),log_pow,Nat.cast_pow]
  calc
    _ ≤ (d:ℝ)^2 * (2*√N) := by gcongr
    _ = (2*(d:ℝ)^2) * √N := by ring
    _ ≤ √N * √N := by gcongr
    _ = (N:ℝ) := mul_self_sqrt hn'.le

theorem machine_entropy [Fintype K] (h : S.Rounded N) (hn : 1 < (N:ℝ))
    (hv : volume K ≤ S.q) (hq : 2000 ≤ S.q)
    (hs : Fintype.card (Site S.B (S.Roles K))+1 ≤ N) :
    (((Fintype.card (Site S.B (S.Roles K))+1) ^
      (Fintype.card (Code (S.Roles K) (S.Keys K) S.q))^2 : ℕ):ℝ) ≤ exp N :=
  entropy_bound hn hs (code_le S hv hq) (by omega) (h.q_power hn.le (by decide))

end Scheme
end ConnectedDS
