module

public import ConnectedDS.ClockGaps
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Finset Real
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Reader

variable {K : Type} [Fintype K] [DecidableEq K] {x n : ℝ}
namespace Dial
variable {p : Spot K → ℕ} {α : Spot K → ℝ} {i j : K} {a b : Row K}

@[expose] def delta (i : K) (b : Option K) (j : K) := (hand b i:ℝ) - hand b j

@[expose] def theta (i : K) (b : Option K) (j : K) :=
  (delta i (if b = some i then none else b) j)⁻¹

theorem direction_change {i j : K} (hne : j ≠ i) :
    delta i none j - delta i (some j) j = 1 := by
  simp [delta,hand,hne]

theorem direction_size (b : Option K) (i j : K) :
    |delta i b j| ≤ 8*(Fintype.card K:ℝ) := by
  have hi : (hand b i:ℝ) ≤ 8*Fintype.card K := by exact_mod_cast hand_le b i
  have hj : (hand b j:ℝ) ≤ 8*Fintype.card K := by exact_mod_cast hand_le b j
  rw [delta,abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (hand b i),Nat.cast_nonneg (α := ℝ) (hand b j)]

theorem direction_gap (b : Option K) (h : j ≠ i) : 1 ≤ |delta i b j| :=
  le_trans (by norm_num) (hand_apart b h)

theorem direction_ne (b : Option K) (h : j ≠ i) : delta i b j ≠ 0 :=
  abs_pos.mp (zero_lt_one.trans_le (direction_gap b h))

namespace Clock
variable (c : Clock p x)
include c

theorem directions : Directions (theta (K := K)) (x^3) := by
  have h := c.high
  refine ⟨h.le (h.c 1) (h.dn 3),fun i b _ j hj => ?_,fun i j k hk => ?_,fun i j hj => ?_⟩
  · rw [theta,abs_inv]
    exact inv_le_one_of_one_le₀ (direction_gap _ hj)
  · by_cases h1 : j=i
    · subst j
      simp [theta]
    simp [theta,delta,hand,h1,hk.symm]
  have hn : (some j : Option K) ≠ some i := by simpa
  have hd := direction_ne (some j) hj
  have he := direction_ne none hj
  simp only [theta,ite_eq_right hn,reduceCtorEq,ite_false]
  rw [inv_sub_inv hd he,direction_change hj,abs_div,abs_one,
    ← mul_div_assoc,mul_one,le_div_iff₀ (abs_pos.mpr (mul_ne_zero hd he)),one_mul,abs_mul]
  refine (mul_le_mul (direction_size _ i j) (direction_size _ i j) (abs_nonneg _) (by positivity)).trans ?_
  rw [show 8*(Fintype.card K:ℝ)*(8*Fintype.card K) = 64*(Fintype.card K:ℝ)^2 by ring]
  exact h.le ((h.c 64).mul (c.cols.pow 2)) (h.dn 3)

end Clock

end Dial

end Reader
end ConnectedDS
