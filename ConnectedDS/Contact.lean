module

public import ConnectedDS.ChainSeparation
public import ConnectedDS.Pole
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Polynomial
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace PathPoly

/-- The full path and its first principal deletion supply the poles.
All three paths below are evaluated with the same clearing T. -/
@[expose] def D (s : List ℤ) := K s * K s.tail
@[expose] def V (s : List ℤ) := K s.tail ^ 2 + K s * K s.tail.tail
@[expose] def base (j r : ℕ) := C 256 * tau * Q j r
@[expose] def fixedPart (s : List ℤ) (j r : ℕ) :=
  U * T * (V s * Q j r + D s * (C 2 * P j r))
@[expose] def varying (r : ℕ) := U * C 2 * T ^ (2*r)

theorem T_ne : T ≠ 0 :=
  mul_ne_zero (C_ne_zero.mpr (by decide)) (pow_ne_zero _ tau_monic.ne_zero)
theorem D_monic (s : List ℤ) : (D s).Monic := (monic_K _).mul (monic_K _)
theorem base_ne (j r : ℕ) : base j r ≠ 0 :=
  mul_ne_zero (mul_ne_zero (C_ne_zero.mpr (by decide)) tau_monic.ne_zero) (monic_Q _ _).ne_zero
theorem varying_ne (r : ℕ) : varying r ≠ 0 :=
  mul_ne_zero (mul_ne_zero U_monic.ne_zero (C_ne_zero.mpr (by decide))) (pow_ne_zero _ T_ne)

theorem K_tail (s : List ℤ) : IsCoprime (ratPoly (K s)) (ratPoly (K s.tail)) := by
  cases s with
  | nil => rw [K_nil,map_one]; exact isCoprime_one_left
  | cons a s => exact K_next _ _

theorem D_V (s : List ℤ) : IsCoprime (ratPoly (D s)) (ratPoly (V s)) := by
  rw [D,V,map_mul,map_add,map_pow,map_mul]
  apply IsCoprime.mul_left
  · rw [IsCoprime.add_mul_left_right_iff]
    exact (K_tail s).pow_right
  · rw [sq,IsCoprime.mul_add_left_right_iff]
    exact (K_tail s).symm.mul_right (K_tail s.tail)

theorem D_Q (s : List ℤ) (j r : ℕ) : IsCoprime (ratPoly (D s)) (ratPoly (Q j r)) := by
  rw [D,map_mul]
  exact (K_Q _ _ _).mul_left (K_Q _ _ _)

theorem D_base (s : List ℤ) (j r : ℕ) :
    IsCoprime (ratPoly (D s)) (ratPoly (base j r)) := by
  rw [base,map_mul,map_mul]
  apply IsCoprime.mul_right _ (D_Q s j r)
  apply IsCoprime.mul_right (coprime_unit _ (rat_C_unit (by decide)))
  rw [D,map_mul]
  exact (K_tau _).mul_left (K_tau _)

theorem D_fixed (s : List ℤ) (j r : ℕ) :
    IsCoprime (ratPoly (D s)) (ratPoly (fixedPart s j r)) := by
  simp only [fixedPart,map_mul,map_add]
  apply IsCoprime.mul_right
  · rw [D,map_mul]
    exact ((K_U _).mul_left (K_U _)).mul_right ((K_T _).mul_left (K_T _))
  · rw [IsCoprime.add_mul_left_right_iff]
    exact (D_V s).mul_right (D_Q s j r)

@[expose] def contact (s : List ℤ) (j r : ℕ) : Pole where
  D := D s
  B := base j r
  R := fixedPart s j r
  J := varying r
  den_ne := mul_ne_zero (D_monic s).ne_zero (base_ne j r)
  slope_ne := mul_ne_zero (D_monic s).ne_zero (varying_ne r)
  den_coprime := D_base s j r
  num_coprime := D_fixed s j r

end PathPoly
end ConnectedDS
