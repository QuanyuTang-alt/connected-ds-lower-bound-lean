module

public import ConnectedDS.Height
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Polynomial
open scoped Classical
noncomputable section
namespace ConnectedDS

/-- A common linear budget for degree and logarithmic mass. -/
@[expose] def Cost (N : ℕ) (f : ℤ[X]) (a : ℕ) := Fits f a ((N : ℝ)^a)

namespace Cost
variable {N a b : ℕ} {f g : ℤ[X]}

theorem mono (h : Cost N f a) (hn : 1 ≤ N) (hab : a ≤ b) : Cost N f b :=
  Fits.mono h hab (pow_le_pow_right₀ (by exact_mod_cast hn) hab)

theorem one (N : ℕ) : Cost N 1 0 := ⟨by simp,by simp⟩
theorem zero (N a : ℕ) : Cost N 0 a := Fits.zero (by positivity)

theorem const {x : ℤ} (h : |(x : ℝ)| ≤ (N : ℝ)^a) : Cost N (C x) a :=
  ⟨by simp, by rw [mass_C]; exact h⟩

theorem var (hn : 1 ≤ N) : Cost N X 1 :=
  ⟨by simp, by rw [mass_X,pow_one]; exact_mod_cast hn⟩

theorem mul (h : Cost N f a) (k : Cost N g b) : Cost N (f*g) (a+b) := by
  unfold Cost
  rw [pow_add]
  exact Fits.mul h k

theorem pow (h : Cost N f a) (n : ℕ) : Cost N (f^n) (n*a) := by
  unfold Cost
  rw [Nat.mul_comm, pow_mul, Nat.mul_comm]
  exact Fits.pow h n

theorem plus (h : Cost N f a) (k : Cost N g a) (hn : 2 ≤ N) : Cost N (f+g) (a+1) := by
  apply (Fits.add h k).mono (Nat.le_succ _)
  rw [pow_succ,← mul_two]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by positivity)

theorem minus (h : Cost N f a) (k : Cost N g a) (hn : 2 ≤ N) : Cost N (f-g) (a+1) := by
  rw [sub_eq_add_neg]
  exact h.plus (Fits.neg k) hn

theorem add (h : Cost N f a) (k : Cost N g b) (hn : 2 ≤ N) : Cost N (f+g) (a+b+1) := by
  have hu : 1 ≤ N := by omega
  exact (h.mono hu (Nat.le_add_right a b)).plus (k.mono hu (Nat.le_add_left b a)) hn

theorem sub (h : Cost N f a) (k : Cost N g b) (hn : 2 ≤ N) : Cost N (f-g) (a+b+1) := by
  rw [sub_eq_add_neg]
  exact h.add (Fits.neg k) hn

end Cost
end ConnectedDS
