module

public import ConnectedDS.Chains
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
open Affine

@[expose] def F := red 3 Y - red 3 T

theorem mod_three (a : ℤ) : red 3 (factor (1+3*a)) = F := by
  rw [factor,map_sub,map_mul,red_C]
  push_cast
  rw [show (3 : ZMod 3) = 0 by decide,zero_mul,add_zero,map_one,one_mul]
  rfl

theorem mod_three_path (s : List ℤ) : red 3 (K s) = F^s.length := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [recurrence,map_sub,map_mul,mod_three,ih,map_mul,map_mul,red_C,
      show ((9 : ℤ) : ZMod 3) = 0 by decide,map_zero,zero_mul,zero_mul,sub_zero,
      List.length_cons,pow_succ']

theorem T_three : IsCoprime (red 3 Y) (red 3 T) := by
  apply YT
  rw [red_C,show ((16 : ℤ) : ZMod 3) = 1 by decide,map_one]
  exact isUnit_one

theorem FT : IsCoprime F (red 3 T) := by
  apply IsCoprime.symm
  exact coprime_change T_three.symm ⟨-1, by unfold F; ring⟩

theorem FU : IsCoprime F (red 3 U) := by
  have hy : IsCoprime F (red 3 Y) :=
    (coprime_change T_three.neg_right (z := F) ⟨1, by unfold F; ring⟩).symm
  rw [Y,map_pow,sq] at hy
  exact hy.of_mul_right_left

theorem weight_unit (j : ℕ) : IsUnit (red 3 (C (weight j))) := by
  rw [red_C,weight,Int.cast_pow]
  exact ((isUnit_iff_ne_zero.mpr (by decide : ((5 : ℤ) : ZMod 3) ≠ 0)).pow j).map C

/-- At the path residue the first term in each two-layer
recurrence vanishes and the second is a unit modulo F. -/
theorem FQ (j r : ℕ) : IsCoprime F (red 3 (Q j r)) := by
  induction r with
  | zero =>
    change IsCoprime F (red 3 1)
    rw [map_one]
    exact isCoprime_one_right
  | succ r ih =>
    rw [Q_step, show diagonal j = 1 + 3*(4*weight j) by unfold diagonal; ring,
      map_sub,map_mul,mod_three,map_mul,map_mul,map_pow,IsCoprime.mul_sub_left_right_iff]
    exact ((coprime_unit _ (weight_unit j)).mul_right FT.pow_right).mul_right ih

theorem K_Q (s : List ℤ) (j r : ℕ) : IsCoprime (ratPoly (K s)) (ratPoly (Q j r)) := by
  apply coprime_of_reduction (p := 3) (monic_K s)
  rw [mod_three_path]
  exact (FQ j r).pow_left

theorem K_U (s : List ℤ) : IsCoprime (ratPoly (K s)) (ratPoly U) := by
  apply coprime_of_reduction (p := 3) (monic_K s)
  rw [mod_three_path]
  exact FU.pow_left

end PathPoly
end ConnectedDS
