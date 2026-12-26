module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Int
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace BinaryForm

/-- An integral binary form representing the required discriminant
pairing modulo d, with at least one odd diagonal. -/
structure Matches (d : ℕ) (u a b c : ℤ) : Prop where
  discr : |a*c - b*b| = d
  odd : Odd a ∨ Odd c
  modEq : ∃ z w : ZMod d, (a : ZMod d) = -u*z*z ∧
    (b : ZMod d) = -u*z*w ∧ (c : ZMod d) = -u*w*w

variable {d : ℕ} {u a b c : ℤ}

theorem Matches.swap (h : Matches d u a b c) : Matches d u c b a := by
  obtain ⟨z,w,ha,hb,hc⟩ := h.modEq
  exact ⟨by rw [mul_comm c a,h.discr],h.odd.symm,w,z,hc,by rw [hb]; ring,ha⟩

theorem Matches.shear (h : Matches d u a b c) (k : ℤ) :
    Matches d u a (b+a*k) (c+2*b*k+a*k*k) := by
  obtain ⟨z,w,ha,hb,hc⟩ := h.modEq
  refine ⟨by rw [show a*(c+2*b*k+a*k*k)-(b+a*k)*(b+a*k) = a*c-b*b by ring,h.discr],
    ?_,z,w+z*k,ha,?_,?_⟩
  · by_cases ho : Odd a
    · exact .inl ho
    obtain ⟨t,ht⟩ := Int.not_odd_iff_even.mp ho
    obtain ⟨s,hs⟩ := h.odd.resolve_left ho
    exact .inr ⟨s+b*k+t*k*k,by rw [ht,hs];ring⟩
  · push_cast
    rw [hb,ha]
    ring
  · push_cast
    rw [hc,hb,ha]
    ring

/-- Use a centred representative of an integral congruence class. -/
theorem nearest (a b : ℤ) (ha : a ≠ 0) : ∃ k : ℤ, 2*|b+a*k| ≤ |a| := by
  have lo := Int.emod_nonneg b ha
  have hi := Int.emod_lt_abs b ha
  have eq := Int.emod_add_mul_ediv b a
  by_cases h : 2*(b%a) ≤ |a|
  · refine ⟨-(b/a),?_⟩
    rw [show b+a*-(b/a) = b%a by rw [mul_neg];omega,abs_of_nonneg lo]
    exact h
  by_cases hp : 0 < a
  · rw [abs_of_pos hp] at h hi ⊢
    refine ⟨-(b/a)-1,?_⟩
    rw [mul_sub,mul_one,mul_neg,abs_of_nonpos (by omega)]
    omega
  · rw [abs_of_nonpos (le_of_not_gt hp)] at h hi ⊢
    refine ⟨-(b/a)+1,?_⟩
    rw [mul_add,mul_one,mul_neg,abs_of_nonpos (by omega)]
    omega

end BinaryForm
end ConnectedDS
