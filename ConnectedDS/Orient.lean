module

public import ConnectedDS.ExtraIndices
public import Mathlib.Data.Matrix.ColumnRowPartitioned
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
variable {I J : Type} [Fintype J] [DecidableEq J] {b : ℕ} {A : Matrix I I ℤ}
  {M N : Matrix (I ⊕ J) (I ⊕ J) ℤ}

@[expose] def anchor (I J : Type) [DecidableEq J] : Matrix (I ⊕ J) J ℤ := fromRows 0 1

@[expose] def patch (A : Matrix I I ℤ) (R : Matrix (I ⊕ J) J ℤ) :=
  fromBlocks A 0 0 (-1) + anchor I J * Rᵀ + R * (anchor I J)ᵀ

/-- Assign each off-diagonal correction to one new endpoint. -/
@[expose] def orient (M : Matrix (I ⊕ J) (I ⊕ J) ℤ) : Matrix (I ⊕ J) J ℤ :=
  Matrix.of fun i j =>
    match i with
    | .inl v => M (.inl v) (.inr j)
    | .inr k => if k = j then (M (.inr k) (.inr k) + 1)/2
      else if Fintype.equivFin J k < Fintype.equivFin J j then M (.inr k) (.inr j) else 0

theorem anchor_left (R : Matrix (I ⊕ J) J ℤ) (i : I ⊕ J) (j : J) :
    (anchor I J * Rᵀ) (.inr j) i = R i j := by
  simp [Matrix.mul_apply,anchor,Matrix.one_apply]

theorem anchor_right (R : Matrix (I ⊕ J) J ℤ) (i : I ⊕ J) (j : J) :
    (R * (anchor I J)ᵀ) i (.inr j) = R i j := by
  simp [Matrix.mul_apply,anchor,Matrix.one_apply]

theorem patch_orient (h : Adds A M) : patch A (orient M) = M := by
  ext (i|i) (j|j)
  · simp [patch,anchor,Matrix.mul_apply,h.keep]
  · rw [patch,Matrix.add_apply,Matrix.add_apply,anchor_right]
    simp [anchor,Matrix.mul_apply,orient]
  · rw [patch,Matrix.add_apply,Matrix.add_apply,anchor_left]
    simp [anchor,Matrix.mul_apply,orient]
    exact congrArg (fun B => B (.inr i) (.inl j)) h.symm
  · rw [patch,Matrix.add_apply,Matrix.add_apply,anchor_right,anchor_left,
      fromBlocks_apply₂₂,Matrix.neg_apply,Matrix.one_apply]
    by_cases he : i = j
    · subst j
      have hh := Int.odd_iff.mp (h.diag i)
      simp only [orient,of_apply,↓reduceIte]
      omega
    have hne := (Fintype.equivFin J).injective.ne he
    rcases lt_or_gt_of_ne hne with ht|ht
    · simp [orient,he,Ne.symm he,ht,not_lt.mpr ht.le]
    · simp [orient,he,Ne.symm he,ht,not_lt.mpr ht.le]
      exact congrArg (fun B => B (.inr i) (.inr j)) h.symm

theorem orient_bound (hm : Bounded M b) (hb : 1 ≤ b) : Bounded (orient M) b := by
  rintro (i|i) j
  · exact hm _ _
  simp only [orient,of_apply]
  split_ifs
  · have := abs_le.mp (hm (.inr i) (.inr i))
    rw [abs_le]
    constructor <;> omega
  · exact hm _ _
  · simp

theorem orient_even (h : Adds A M) (i : I ⊕ J) (j : J) (he : i ≠ .inr j) :
    Even (orient M i j) := by
  cases i with
  | inl i => exact h.off _ j he
  | inr i =>
    have hi : i ≠ j := fun ht => he (congrArg Sum.inr ht)
    simp only [orient,of_apply,hi,↓reduceIte]
    split
    · exact h.off _ j he
    · exact Even.zero

end Border
end ConnectedDS
