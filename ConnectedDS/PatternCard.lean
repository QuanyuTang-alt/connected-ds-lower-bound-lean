module

public import ConnectedDS.ZeroPatterns
public import ConnectedDS.HeightCount
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Polynomial Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Patterns
variable {I : Type} [Fintype I] {p : I → ℤ[X]} {d b : ℕ}

theorem test_bounds (hp : ∀ i, Fits (p i) d ((2:ℝ)^b)) (s : Finset I) :
    Fits (test p s) (Fintype.card I*d) ((2:ℝ)^(b*Fintype.card I)) := by
  have hh := Fits.prod (s := s) (D := fun _ => d) (B := fun _ => (2:ℝ)^b)
    (p := p) (fun i _ => hp i)
  rw [sum_const,smul_eq_mul,prod_const] at hh
  rw [pow_mul]
  apply hh.mono (Nat.mul_le_mul_right _ (card_le_univ _))
  exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (card_le_univ _)

theorem count (hp : ∀ i, Fits (p i) d ((2:ℝ)^b)) :
    (all p).card ≤ (Fintype.card I + b*Fintype.card I + 2) * (Fintype.card I*d+1) := by
  let m := Fintype.card I
  let f (S : Finset (Finset I)) := ∑ s ∈ S, test p s
  have hi : Set.InjOn f (all p).powerset := by
    intro S hS T hT he
    exact distinguish p (mem_powerset.mp hS) (mem_powerset.mp hT) he
  have hs (S : Finset (Finset I)) (_ : S ∈ (all p).powerset) :
      Fits (f S) (m*d) ((2:ℝ)^(m+b*m)) := by
    rw [pow_add]
    have hc : S.card ≤ 2^m := by simpa [m] using card_le_univ S
    have hc' : (S.card : ℝ) ≤ 2^m := by exact_mod_cast hc
    exact (Fits.sum (s := S) (fun s _ => test_bounds hp s)).mono le_rfl
      (mul_le_mul_of_nonneg_right hc' (by positivity))
  have h := box_count hi hs
  rw [card_powerset] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

end Patterns
end ConnectedDS
