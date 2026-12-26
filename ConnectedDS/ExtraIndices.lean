module

public import ConnectedDS.Enlarge
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Border
variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] {b : ℕ} {A : Matrix I I ℤ}
    {M : Matrix (I ⊕ J) (I ⊕ J) ℤ}

/-- A spare diagonal of the given odd residue, with no other entries. -/
@[expose] def spare (a : ℤ) : ℤ := if (a+1)%4 = 0 then -1 else 1

theorem spare_abs (a : ℤ) : |spare a| = 1 := by unfold spare;split <;> norm_num

theorem spare_parity (a : ℤ) : (spare a : ZMod 2) = 1 := by
  unfold spare
  split <;> decide

theorem spare_value {a : ℤ} (ha : Odd a) : (spare a+1)/2 % 2 = (a+1)/2 % 2 := by
  rw [Int.odd_iff] at ha
  unfold spare
  split <;> omega

omit [Fintype I] [DecidableEq I] [Fintype J] in
theorem Adds.diag (h : Adds A M) (j : J) : Odd (M (.inr j) (.inr j)) := by
  rw [← ZMod.intCast_eq_one_iff_odd]
  change reduceM 2 M (.inr j) (.inr j) = 1
  rw [h.parity,fromBlocks_apply₂₂,Matrix.one_apply_eq]

omit [Fintype I] [DecidableEq I] [Fintype J] in
theorem Adds.off (h : Adds A M) (i : I ⊕ J) (j : J) (hne : i ≠ .inr j) :
    Even (M i (.inr j)) := by
  rw [← ZMod.intCast_eq_zero_iff_even]
  change reduceM 2 M i (.inr j) = 0
  rw [h.parity]
  cases i <;> simp_all

@[expose] def pad (M : Matrix (I ⊕ J) (I ⊕ J) ℤ) (v : K → ℤ) :
    Matrix (I ⊕ (J ⊕ K)) (I ⊕ (J ⊕ K)) ℤ :=
  let e := (Equiv.sumAssoc I J K).symm
  (grow M 0 (diagonal (fun i => spare (v i)))).submatrix e e

omit [Fintype I] [DecidableEq I] [Fintype J] [Fintype K] in
theorem Adds.pad (h : Adds A M) (v : K → ℤ) : Adds A (Border.pad M v) := by
  apply h.combine _ _ rfl
  apply adds_grow h.symm
  · ext i j;exact Int.cast_zero
  · ext i j
    by_cases he : i = j <;>
      simp [he,reduceM,Matrix.one_apply,spare_parity]
  · exact diagonal_transpose _

theorem pad_det (M : Matrix (I ⊕ J) (I ⊕ J) ℤ) (v : K → ℤ) :
    |(pad M v).det| = |M.det| := by
  dsimp only [pad]
  rw [det_submatrix_equiv_self,grow,det_fromBlocks_zero₁₂,abs_mul,det_diagonal,
    Finset.abs_prod]
  simp [spare_abs]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] in
theorem pad_bound (hm : Bounded M b) (hb : 1 ≤ b) (v : K → ℤ) : Bounded (pad M v) b := by
  have ht : Bounded (diagonal (fun i => spare (v i))) b := by
    intro i j
    by_cases he : i = j <;> simp [he,spare_abs]; omega
  have hz : Bounded (0 : Matrix (I ⊕ J) K ℤ) b := fun i j => by simp
  exact fun i j => bounded_grow hm hz ht le_rfl le_rfl le_rfl _ _

end Border
end ConnectedDS
