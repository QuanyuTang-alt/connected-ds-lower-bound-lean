module

public import ConnectedDS.Scale
import Mathlib.Data.Nat.Factorial.Basic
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

/-- Upper bounds on the logarithms of positive height budgets. -/
structure BitBound (N d : ℕ) (x : ℝ) : Prop where
  one : 1 ≤ x
  bits : log x ≤ (N : ℝ)^d

namespace BitBound
variable {N d e n : ℕ} {x y : ℝ}

theorem pos (h : BitBound N d x) : 0 < x := zero_lt_one.trans_le h.one

theorem of_le (hx : 1 ≤ x) (h : x ≤ (N : ℝ)^d) : BitBound N d x :=
  ⟨hx, le_trans (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hx))
    ((sub_le_self _ zero_le_one).trans h)⟩

theorem mono (h : BitBound N d x) (hn : (1 : ℝ) ≤ N) (he : d ≤ e) :
    BitBound N e x :=
  ⟨h.one, h.bits.trans (pow_le_pow_right₀ hn he)⟩

theorem mul (hx : BitBound N d x) (hy : BitBound N e y) (hn : (2 : ℝ) ≤ N) :
    BitBound N (max d e + 1) (x*y) := by
  have hu : (1 : ℝ) ≤ N := by linarith
  refine ⟨one_le_mul_of_one_le_of_one_le hx.one hy.one, ?_⟩
  rw [log_mul hx.pos.ne' hy.pos.ne', pow_succ]
  calc
    _ ≤ (N : ℝ) ^ (max d e) + (N : ℝ) ^ (max d e) :=
      add_le_add (hx.mono hu (le_max_left _ _)).bits (hy.mono hu (le_max_right _ _)).bits
    _ ≤ _ := by rw [← mul_two]; gcongr

theorem pow (hx : BitBound N d x) (hn : (n : ℝ) ≤ (N : ℝ)^e) :
    BitBound N (e + d) (x^n) := by
  refine ⟨one_le_pow₀ hx.one, ?_⟩
  rw [log_pow, pow_add]
  exact mul_le_mul hn hx.bits (log_nonneg hx.one) (by positivity)

theorem add (hx : BitBound N d x) (hy : BitBound N e y) (hn : (2 : ℝ) ≤ N) :
    BitBound N (max 1 (max d e + 1) + 1) (x+y) := by
  have hu := hx.mul hy hn
  have ht : BitBound N 1 2 := of_le (by norm_num) (by simpa using hn)
  have hle : x + y ≤ 2 * (x*y) := by
    nlinarith only [mul_le_mul_of_nonneg_left hy.one hx.pos.le,
      mul_le_mul_of_nonneg_right hx.one hy.pos.le]
  exact ⟨hx.one.trans (le_add_of_nonneg_right hy.pos.le),
    (log_le_log (add_pos hx.pos hy.pos) hle).trans (ht.mul hu hn).bits⟩

theorem factorial (h : (n : ℝ) ≤ (N : ℝ)^d) :
    BitBound N (d + d) n.factorial := by
  have hp : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hu : (n.factorial : ℝ) ≤ (n : ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
  refine ⟨hp, (log_le_log (zero_lt_one.trans_le hp) hu).trans ?_⟩
  have h0 : log (n : ℝ) ≤ (N : ℝ)^d := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    exact (of_le (by exact_mod_cast hn) h).bits
  rw [log_pow, pow_add]
  exact (mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right h (by positivity))

end BitBound
end ConnectedDS
