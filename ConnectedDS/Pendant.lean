module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Matrix.ColumnRowPartitioned

public section
open Matrix
namespace ConnectedDS

variable {R I J : Type} [CommRing R] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

/-- Eliminate a coupled block when a particular solution is known. No
invertibility of either diagonal block is needed in this identity. -/
theorem det_eliminate (A : Matrix J J R) (B : Matrix J I R)
    (C S : Matrix I J R) (D : Matrix I I R) (h : D * S = C) :
    (fromBlocks A B C D).det = (A - B * S).det * D.det := by
  let P := fromBlocks (1 : Matrix J J R) (0 : Matrix J I R) (-S) (1 : Matrix I I R)
  have hp : P.det = 1 := by simp [P]
  calc
    _ = (fromBlocks A B C D * P).det := by rw [det_mul, hp, mul_one]
    _ = _ := by
      simp [P, fromBlocks_multiply, h, det_fromBlocks_zero₂₁, sub_eq_add_neg]

theorem det_off_diagonal (D : Matrix I I R) :
    (fromBlocks D (-1 : Matrix I I R) (-1 : Matrix I I R) 0).det = (-1 : R) ^ Fintype.card I := by
  let P := fromBlocks (1 : Matrix I I R) (-1) 0 (1 : Matrix I I R)
  have hp : P.det = 1 := by simp [P]
  have hp' : fromBlocks D (-1 : Matrix I I R) (-1 : Matrix I I R) 0 * P = fromBlocks D (-D + -1) (-1) 1 := by
    simp [P, fromBlocks_multiply]
  calc
    _ = (fromBlocks D (-1 : Matrix I I R) (-1 : Matrix I I R) 0 * P).det := by rw [det_mul, hp, mul_one]
    _ = _ := by
      rw [hp', det_fromBlocks_one₂₂]
      have he : D - (-D + -1) * (-1) = -1 := by
        rw [Matrix.mul_neg, Matrix.mul_one, neg_add, neg_neg, neg_neg, sub_add_eq_sub_sub, sub_self,
          zero_sub]
      rw [he, det_neg, det_one, mul_one]

/-- The matrix on the marked vertices and the two added pendant levels.
The diagonal shift on the new vertices is T. -/
@[expose] def pendant (D T : Matrix I I R) : Matrix ((I ⊕ I) ⊕ I) ((I ⊕ I) ⊕ I) R :=
  fromBlocks (fromBlocks D (-1) (-1) T) (fromRows 0 (-1)) (fromCols 0 (-1)) T

theorem det_pendant (D T : Matrix I I R) (ht : T * T = 1) :
    (pendant D T).det = (-1 : R) ^ Fintype.card I * T.det := by
  let S : Matrix I (I ⊕ I) R := fromCols 0 (-T)
  have hs : T * S = fromCols 0 (-1) := by simp [S, ht]
  rw [pendant, det_eliminate _ _ _ S _ hs]
  rw [show fromBlocks D (-1) (-1) T - fromRows 0 (-1) * S =
      fromBlocks D (-1 : Matrix I I R) (-1 : Matrix I I R) 0 by
        rw [sub_eq_add_neg]
        simp only [S, fromRows_mul_fromCols, Matrix.zero_mul, Matrix.mul_zero, neg_mul_neg,
          Matrix.one_mul, fromBlocks_neg, fromBlocks_add, neg_zero, add_zero, add_neg_cancel]]
  rw [det_off_diagonal]

omit [Fintype J] [DecidableEq J] in
/-- The inverse block on the distinguished vertices vanishes. The formula
is expressed as a solution identity to make it valid over commutative rings. -/
theorem pendant_solve (D T : Matrix I I R) (ht : T * T = 1) (C : Matrix I J R) :
    pendant D T * fromRows (fromRows 0 (-C)) (-(T * C)) =
      fromRows (fromRows C 0) 0 := by
  simp only [pendant, fromBlocks_mul_fromRows, fromCols_mul_fromRows,
    fromRows_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.one_mul, ← Matrix.mul_assoc, ht]
  ext i j
  rcases i with (i | i) | i <;> simp

/-- The two levels do not change the exterior block at the shifts +1 and -1. -/
theorem det_two_levels (A : Matrix J J R) (B : Matrix J I R) (C : Matrix I J R)
    (D : Matrix I I R) (t : R) (ht : t * t = 1) :
    (fromBlocks A (fromCols (fromCols B 0) 0)
      (fromRows (fromRows C 0) 0) (pendant D (t • 1))).det =
      A.det * (-t) ^ Fintype.card I := by
  have hT : (t • (1 : Matrix I I R)) * (t • (1 : Matrix I I R)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ht, one_smul]
  rw [det_eliminate _ _ _ _ _ (pendant_solve D _ hT C), det_pendant D _ hT]
  rw [neg_eq_neg_one_mul t, mul_pow]
  simp [fromCols_mul_fromRows]

end ConnectedDS
