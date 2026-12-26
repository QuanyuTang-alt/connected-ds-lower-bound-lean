module

public import ConnectedDS.Sample
public import ConnectedDS.BitBound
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

/-- Logarithmic cost of the common denominator, coefficient lists,
intermediate evaluations, and the next pair of affine outputs. -/
theorem sample_bits {N m L k : ℕ} {h R : ℝ}
    (hn : 2 ≤ N) (hm : m ≤ N) (hl : L ≤ N) (hk : k ≤ N)
    (hh : BitBound N 16 h) (hr : BitBound N 16 R) :
    BitBound N 32 (2 * (R * (Sample.codeMass m L k h * (2 * h) ^ k))) := by
  have hn' : (2 : ℝ) ≤ N := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ N := by linarith
  have hl' : (L : ℝ) ≤ (N : ℝ)^1 := by rw [pow_one]; exact_mod_cast hl
  have hm' : (m : ℝ) ≤ (N : ℝ)^1 := by rw [pow_one]; exact_mod_cast hm
  have hk' : (k : ℝ) ≤ (N : ℝ)^1 := by rw [pow_one]; exact_mod_cast hk
  have hp : ((m + k : ℕ) : ℝ) ≤ (N : ℝ)^2 := by
    push_cast
    simp only [pow_one] at hm' hk'
    nlinarith
  have ht : (2 : ℝ) ≤ (N : ℝ)^1 := by simpa
  have ht' : ((2 : ℕ) : ℝ) ≤ (N : ℝ)^1 := by simpa
  have hs {a : ℕ} (ha : a ≤ N) : BitBound N 2 ((a : ℝ)+1) := by
    refine BitBound.of_le (by simp) ?_
    have h : (a : ℝ) ≤ N := by exact_mod_cast ha
    nlinarith
  have two : BitBound N 1 2 := BitBound.of_le (by norm_num) ht
  have a := two.mul (((hs hl).pow ht').mul ((BitBound.factorial hl').mul
    (two.pow hl') hn') hn' |>.mul (hh.pow hk') hn') hn'
  have b := (BitBound.factorial hp).mul ((two.pow hm').mul
    (((hs hk).mul a hn').pow hk') hn') hn'
  exact (two.mul (hr.mul (b.mul ((two.mul hh hn').pow hk') hn') hn') hn').mono hn1 (by decide)

theorem list_count_bits {N m k : ℕ} (hn : 2 ≤ N) (hm : m ≤ N) (hk : k ≤ N) :
    BitBound N 6 (((2 ^ (m * (m + k)) : ℕ) : ℝ) + 1) := by
  have hn' : (2 : ℝ) ≤ N := by exact_mod_cast hn
  have h2 : BitBound N 1 2 := BitBound.of_le (by norm_num) (by simpa)
  have h1 : BitBound N 0 1 := BitBound.of_le le_rfl (by simp)
  have hp : ((m * (m + k) : ℕ) : ℝ) ≤ (N : ℝ)^3 := by
    have ham : (m : ℝ) ≤ N := by exact_mod_cast hm
    have hak : (k : ℝ) ≤ N := by exact_mod_cast hk
    rw [Nat.cast_mul, Nat.cast_add, pow_succ', pow_two]
    gcongr
    nlinarith
  push_cast
  exact (h2.pow hp).add h1 hn'

end ConnectedDS
