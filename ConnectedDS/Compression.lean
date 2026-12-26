module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

public section
open Matrix
noncomputable section
namespace ConnectedDS

variable {F V K : Type} [Field F] [Fintype V] [DecidableEq V]
  [Fintype K] [DecidableEq K]

/-- Matrix of pairings of the marked vectors through the inverse of A. -/
@[expose] def compression (A : Matrix V V F) (Y : Matrix V K F) : Matrix K K F :=
  Yᵀ * A⁻¹ * Y

@[expose] def shift (X : Matrix V V F) (t : F) := t • (1 : Matrix V V F) - X

/-- A determinant evaluated with the indicated interactions between the marks. -/
@[expose] def perturbed (A : Matrix V V F) (Y : Matrix V K F) (H : Matrix K K F) :=
  A - Y * H * Yᵀ

theorem det_perturbed (A : Matrix V V F) (Y : Matrix V K F) (H : Matrix K K F)
    (ha : IsUnit A.det) :
    (perturbed A Y H).det = A.det * (1 - H * compression A Y).det := by
  have h := Matrix.det_add_mul (-Y) (H * Yᵀ) ha
  simpa only [perturbed, compression, sub_eq_add_neg, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_assoc] using h

theorem det_perturbed_add (A : Matrix V V F) (Y : Matrix V K F) (H D : Matrix K K F)
    (ha : IsUnit (perturbed A Y H).det) :
    (perturbed A Y (H+D)).det = (perturbed A Y H).det *
      (1 - D * compression (perturbed A Y H) Y).det := by
  rw [← det_perturbed _ _ _ ha]
  simp only [perturbed, Matrix.mul_add, Matrix.add_mul, sub_add_eq_sub_sub]

omit [Fintype K] [DecidableEq K] in
theorem compression_symm (A : Matrix V V F) (Y : Matrix V K F) (ha : Aᵀ = A) :
    (compression A Y)ᵀ = compression A Y := by
  simp only [compression, transpose_mul, transpose_transpose, transpose_nonsing_inv,
    ha, Matrix.mul_assoc]

omit [Fintype V] [DecidableEq V] [DecidableEq K] in
theorem perturbed_symm (A : Matrix V V F) (Y : Matrix V K F) (H : Matrix K K F)
    (ha : Aᵀ = A) (hh : Hᵀ = H) : (perturbed A Y H)ᵀ = perturbed A Y H := by
  simp only [perturbed, transpose_sub, transpose_mul, transpose_transpose, ha, hh,
    Matrix.mul_assoc]

/-- Recover the original marked inverse from the one with a fixed interaction
matrix. The determinant identity proves invertibility of the small correction. -/
theorem remove_perturbation (A : Matrix V V F) (Y : Matrix V K F) (H : Matrix K K F)
    (ha : IsUnit A.det) (hb : IsUnit (perturbed A Y H).det) :
    compression A Y = compression (perturbed A Y H) Y *
      (1 + H * compression (perturbed A Y H) Y)⁻¹ := by
  let B := perturbed A Y H
  have he : B + Y * H * Yᵀ = A := sub_add_cancel _ _
  have hd : IsUnit (1 + H * compression B Y).det := by
    have hd' := det_perturbed B Y (-H) hb
    have h0 : perturbed B Y (-H) = A := by
      simpa only [perturbed, Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add] using he
    rw [h0, Matrix.neg_mul, sub_neg_eq_add] at hd'
    rw [hd'] at ha
    exact isUnit_of_mul_isUnit_right ha
  have h1 : A * B⁻¹ = 1 + Y * H * Yᵀ * B⁻¹ := by
    rw [← he, Matrix.add_mul, Matrix.mul_nonsing_inv B hb]
  have h2 : compression A Y * (1 + H * compression B Y) = compression B Y := by
    have h := congrArg (fun M : Matrix V V F => Yᵀ * A⁻¹ * M * Y) h1
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_right A _ ha] at h
    simpa only [compression, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
      using h.symm
  change compression A Y = compression B Y * (1 + H * compression B Y)⁻¹
  conv => rhs; lhs; rw [← h2]
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd, Matrix.mul_one]

variable {L : Type} [Fintype L] [DecidableEq L]

/-- Select a list of coordinate columns, with repetitions allowed. -/
@[expose] def selector (p : L → K) : Matrix K L F :=
  Matrix.of fun i l => if i = p l then 1 else 0

@[expose] def hits (p : L → K) (i : K) : F :=
  ∑ l, if i = p l then 1 else 0

omit [Fintype K] [DecidableEq L] in
theorem selector_mul_transpose (p : L → K) :
    (selector p : Matrix K L F) * (selector p)ᵀ = diagonal (hits p) := by
  ext i j
  by_cases h : i = j
  · subst j
    rw [diagonal_apply_eq, Matrix.mul_apply, hits]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hi : i = p l <;> simp [selector, hi]
  · rw [diagonal_apply_ne _ h, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    simp only [selector, transpose_apply, of_apply]
    split <;> split <;> simp
    exact (h (by grind)).elim

omit [Fintype L] [DecidableEq L] in
theorem selector_compress (D : Matrix K K F) (p : L → K) :
    (selector p)ᵀ * D * selector p = D.submatrix p p := by
  ext i j
  simp [Matrix.mul_apply, selector, ite_mul, mul_ite]

theorem det_select (D : Matrix K K F) (p : L → K) :
    (1 - diagonal (hits p) * D).det = (1 - D.submatrix p p).det := by
  rw [← selector_mul_transpose, Matrix.mul_assoc, Matrix.det_one_sub_mul_comm,
    selector_compress]

theorem det_select_one (D : Matrix K K F) (i : K) :
    (1 - diagonal (hits (fun _ : Unit => i)) * D).det = 1 - D i i := by
  rw [det_select, Matrix.det_unique]
  simp

theorem det_select_two (D : Matrix K K F) (i j : K) :
    (1 - diagonal (hits ![i,j]) * D).det =
      (1 - D i i) * (1 - D j j) - D i j * D j i := by
  rw [det_select, det_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.submatrix_apply]
  simp

/-- Constant, one-coordinate and two-coordinate evaluations recover the
marked inverse up to signs. Nonnegativity fixes the signs. -/
theorem det_tests_injective {D E : Matrix K K ℝ}
    (hd : Dᵀ = D) (he : Eᵀ = E)
    (nd : ∀ i j, 0 ≤ D i j) (ne : ∀ i j, 0 ≤ E i j)
    (tests : ∀ s : K → ℝ, (1 - diagonal s * D).det = (1 - diagonal s * E).det) :
    D = E := by
  have diag (i : K) : D i i = E i i := by
    have h := tests (hits (fun _ : Unit => i))
    rw [det_select_one, det_select_one] at h
    linarith
  ext i j
  have h := tests (hits ![i,j])
  rw [det_select_two, det_select_two, diag i, diag j,
    ← transpose_apply D i j, hd, ← transpose_apply E i j, he] at h
  exact (mul_self_inj_of_nonneg (nd i j) (ne i j)).mp (by linarith)

/-- Pointwise form of identification by a coefficient list. It suffices
that all diagonal perturbations have the same determinant. -/
theorem compression_of_tests {W : Type} [Fintype W] [DecidableEq W]
    (A : Matrix V V ℝ) (B : Matrix W W ℝ) (Y : Matrix V K ℝ) (Z : Matrix W K ℝ)
    (H : Matrix K K ℝ)
    (sa : Aᵀ = A) (sb : Bᵀ = B) (sh : Hᵀ = H)
    (ha : IsUnit A.det) (hb : IsUnit B.det)
    (pa : IsUnit (perturbed A Y H).det) (pb : IsUnit (perturbed B Z H).det)
    (na : ∀ i j, 0 ≤ compression (perturbed A Y H) Y i j)
    (nb : ∀ i j, 0 ≤ compression (perturbed B Z H) Z i j)
    (h : ∀ s : K → ℝ, (perturbed A Y (H + diagonal s)).det =
      (perturbed B Z (H + diagonal s)).det) :
    compression A Y = compression B Z := by
  have he : (perturbed A Y H).det = (perturbed B Z H).det := by
    simpa using h 0
  have hd : compression (perturbed A Y H) Y = compression (perturbed B Z H) Z := by
    apply det_tests_injective (compression_symm _ _ (perturbed_symm _ _ _ sa sh))
      (compression_symm _ _ (perturbed_symm _ _ _ sb sh)) na nb
    intro s
    have ht := h s
    rw [det_perturbed_add _ _ _ _ pa, det_perturbed_add _ _ _ _ pb, he] at ht
    exact mul_left_cancel₀ pb.ne_zero ht
  rw [remove_perturbation A Y H ha pa, remove_perturbation B Z H hb pb, hd]

omit [DecidableEq K] in
/-- Cancellation of the determinant of the attachment at a regular point. -/
theorem join_det {W : Type} [Fintype W] [DecidableEq W]
    (X : Matrix V V F) (G : Matrix W W F) (Y : Matrix V K F) (U : Matrix W K F)
    (t : F) (hg : IsUnit (shift G t).det) :
    (shift (fromBlocks X (Y * Uᵀ) (U * Yᵀ) G) t).det =
      (shift G t).det * (perturbed (shift X t) Y (compression (shift G t) U)).det := by
  obtain ⟨hi⟩ := ((shift G t).isUnit_iff_isUnit_det.mpr hg).nonempty_invertible
  have hs : shift (fromBlocks X (Y * Uᵀ) (U * Yᵀ) G) t =
      fromBlocks (shift X t) (-(Y * Uᵀ)) (-(U * Yᵀ)) (shift G t) := by
    ext (i | i) (j | j) <;> simp [shift, Matrix.one_apply]
  rw [hs, det_fromBlocks₂₂, invOf_eq_nonsing_inv]
  simp only [perturbed, compression, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

end ConnectedDS
