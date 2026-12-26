module

public import ConnectedDS.Dial
public import ConnectedDS.NumericLayout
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

structure Clock (p : Spot K → ℕ) (x : ℝ) : Prop where
  high : High x
  few : (Fintype.card K:ℝ) ≤ x
  time : ∀ a i, (p (a,i):ℝ) =
    x^1950 + phase a.1*x^1730 + (if a.2 then x^1710 else 0) + x^1680*hand a.1.2 i

theorem clock_nat (y : ℕ) (h : High (y:ℝ)) (hk : Fintype.card K ≤ y) :
    Clock (size (K := K) y) y := by
  refine ⟨h,by exact_mod_cast hk,fun a i => ?_⟩
  simp only [size,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,apply_ite Nat.cast,Nat.cast_zero]

namespace Clock
variable (c : Clock p x)
include c

theorem pos : 0 < x := c.high.pos

theorem cols : Up x (Fintype.card K) 1 :=
  ⟨c.pos,Nat.cast_nonneg _,by rw [zpow_one]; exact c.few⟩

theorem count : (Fintype.card (Spot K):ℝ) ≤ x^4 := by
  have h := c.high
  rw [card]
  push_cast
  rw [show (51:ℝ)*(Fintype.card K+1)*2 = 102*(Fintype.card K+1) by ring]
  exact h.le (((h.c 102).mul (h.plus c.cols (h.c 1))).mul c.cols) (h.dn 4)

theorem sizes (hl : x^2000 ≤ n) (hu : n ≤ x^2001) :
    Sizes x n (Fintype.card K) (Fintype.card (Spot K)) :=
  ⟨c.high,hl,hu,Nat.cast_nonneg _,c.few,Nat.cast_nonneg _,c.count⟩

theorem tick (b : Option K) (i : K) :
    x^1680 * hand b i ≤ x^1682 := by
  have h := c.high
  have hl : (hand b i:ℝ) ≤ 8*Fintype.card K := by exact_mod_cast hand_le b i
  exact le_trans (mul_le_mul_of_nonneg_left hl (h.up 1680).ge)
    (h.le ((h.up 1680).mul ((h.c 8).mul c.cols)) (h.dn 1682))

theorem bound (a : Row K) (i : K) :
    x^1950 + phase a.1*x^1730 ≤ (p (a,i):ℝ) ∧
    (p (a,i):ℝ) ≤ x^1950 + phase a.1*x^1730 + 2*x^1710 := by
  have h := c.high
  have hx := c.pos
  rw [c.time]
  have hu := (c.tick a.1.2 i).trans (h.le (h.up 1682) (h.dn 1710))
  have hz : 0 ≤ x^1680 * hand a.1.2 i := by positivity
  split <;> constructor <;> linarith [(h.up 1710).ge]

theorem low (l : Spot K) : x^1950 ≤ (p l:ℝ) := by
  have hx := c.pos
  exact (le_add_of_nonneg_right (by positivity)).trans (c.bound l.1 l.2).1

theorem limit (l : Spot K) :
    (p l:ℝ) + 2 ≤ x^1950 + 52*(Fintype.card K+1:ℝ)*x^1730 := by
  have h := c.high
  have hp : (phase l.1.1:ℝ) < 51*(Fintype.card K+1:ℝ) := by exact_mod_cast phase_lt _
  have hx := h.le (h.plus ((h.c 2).mul (h.up 1710)) (h.c 2)) (h.dn 1730)
  have hc := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card K)) (h.up 1730).ge
  linarith only [(c.bound l.1 l.2).2,mul_le_mul_of_nonneg_right hp.le (h.up 1730).ge,hx,hc]

theorem high_size (l : Spot K) : (p l:ℝ) + 2 ≤ x^1950 + x^1734 := by
  have h := c.high
  exact (c.limit l).trans (add_le_add_right
    (h.le (((h.c 52).mul (h.plus c.cols (h.c 1))).mul (h.up 1730)) (h.dn 1734)) _)

end Clock

end Dial

end Reader
end ConnectedDS
