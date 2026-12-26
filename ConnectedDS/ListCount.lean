module

public import ConnectedDS.Scale
public import Mathlib.Data.Fintype.Perm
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

/-- One independent permutation for each row of each block. -/
abbrev Word (g d B : ℕ) := Fin B → Fin d → Equiv.Perm (Fin g)

theorem word_card (g d B : ℕ) :
    Fintype.card (Word g d B) = g.factorial ^ (d * B) := by
  simp [Word, Fintype.card_perm, pow_mul]

theorem log_factorial_lower {g : ℕ} (hg : 4 ≤ g) :
    (g : ℝ) * log g ≤ 4 * log g.factorial := by
  let m := g / 2
  let n := g - m
  have h : m.factorial * (m+1)^n ≤ g.factorial := by
    simpa [show m + n = g by unfold n m; omega] using
      (Nat.factorial_mul_pow_le_factorial (m := m) (n := n))
  have hp : (m+1)^n ≤ g.factorial :=
    (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans h
  have hq : ((m : ℝ)+1)^n ≤ g.factorial := by exact_mod_cast hp
  have hlog := log_le_log (by positivity) hq
  rw [log_pow] at hlog
  have hm : (g : ℝ) ≤ 2 * ((m : ℝ) + 1) := by exact_mod_cast (show g ≤ 2 * (m + 1) by unfold m; omega)
  have hn : (g : ℝ) ≤ 2 * n := by exact_mod_cast (show g ≤ 2 * n by unfold n m; omega)
  have h4 : (4 : ℝ) ≤ g := by exact_mod_cast hg
  have hs : log g ≤ 2 * log ((m : ℝ)+1) := by
    have hx := log_le_log (by linarith : (0 : ℝ) < g)
      (show (g : ℝ) ≤ ((m : ℝ)+1)^2 by nlinarith)
    simpa [log_pow] using hx
  have h0 := log_nonneg (show (1 : ℝ) ≤ g by linarith)
  nlinarith only [mul_le_mul hn hs h0 (by positivity), hlog]

theorem word_many {N g d B : ℕ} (hg : 4 ≤ g)
    (hs : 400 * scale N ≤ ((g*d*B : ℕ) : ℝ) * log g) :
    window N^100 ≤ (Fintype.card (Word g d B) : ℝ) := by
  rw [word_card, Nat.cast_pow]
  have h0 := Nat.factorial_pos g
  have hw := window_pos N
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow, window, log_exp]
  push_cast at hs ⊢
  linarith only [hs, mul_le_mul_of_nonneg_left (log_factorial_lower hg)
    (by positivity : 0 ≤ (d : ℝ) * B)]

end ConnectedDS
