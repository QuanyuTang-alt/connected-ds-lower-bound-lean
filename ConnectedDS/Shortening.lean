module

public import ConnectedDS.IntegralSchur
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Border
variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℤ}

/-- Bounds in the proof are entrywise. -/
@[expose] def Bounded {I J : Type} (A : Matrix I J ℤ) (b : ℕ) :=
  ∀ i j, |A i j| ≤ b

@[expose] def Short (A : Matrix I I ℤ) (x : I → ℤ) :=
  ∀ i, |(cof A *ᵥ x) i| ≤ (modulus A : ℤ)

/-- Add twice an integral matrix column combination to reach a
representative in the centred fundamental parallelepiped. -/
theorem shorten (hn : A.det ≠ 0) (v : I → ℤ) :
    ∃ w : I → ℤ, Short A (v + (2 : ℤ) • (A *ᵥ w)) := by
  have hp : (modulus A : ℤ) ≠ 0 := by simpa using hn
  choose w hw using fun i => BinaryForm.nearest (2*(modulus A : ℤ)) ((cof A *ᵥ v) i)
    (by omega)
  refine ⟨w, fun i => ?_⟩
  rw [mulVec_add,mulVec_smul,undo_right,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,← mul_assoc]
  specialize hw i
  rw [abs_of_nonneg (by positivity : (0:ℤ) ≤ 2*(modulus A:ℤ))] at hw
  omega

omit [DecidableEq I] in
theorem dot_le {b c : ℕ} {x y : I → ℤ} (hx : ∀ i, |x i| ≤ b) (hy : ∀ i, |y i| ≤ c) :
    |x ⬝ᵥ y| ≤ (Fintype.card I : ℤ)*b*c := by
  calc
    _ ≤ ∑ i, |x i*y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : I, (b:ℤ)*c := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (hx i) (hy i) (abs_nonneg _) (by positivity)
    _ = _ := by rw [Finset.sum_const,card_univ,nsmul_eq_mul,mul_assoc]

theorem Short.bound {b : ℕ} {v : I → ℤ} (h : Short A v) (hn : A.det ≠ 0)
    (ha : Bounded A b) (i : I) : |v i| ≤ ((Fintype.card I*b : ℕ) : ℤ) := by
  have hp : 0 < (modulus A : ℤ) := by rw [modulus_eq];exact abs_pos.mpr hn
  have he := dot_le (x := A i) (ha i) h
  change |(A *ᵥ (cof A *ᵥ v)) i| ≤ _ at he
  rw [undo_left,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hp,mul_comm (modulus A : ℤ)] at he
  rw [Nat.cast_mul]
  exact le_of_mul_le_mul_right he hp

omit [DecidableEq I] in
theorem even_corrected {v : I → ℤ} (he : ∀ i, Even (v i)) (w : I → ℤ) (i : I) :
    Even ((v + (2 : ℤ) • (A *ᵥ w)) i) := by
  exact (he i).add (even_two_mul _)

end Border
end ConnectedDS
