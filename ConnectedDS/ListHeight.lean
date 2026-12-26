module

public import ConnectedDS.CoefficientLists
public import ConnectedDS.Height
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

public section
open Matrix Polynomial
open scoped Classical
noncomputable section
namespace ConnectedDS
variable {V K : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]

/-- A k-column border costs only k times the common denominator degree,
even when the exterior is large. -/
theorem detList_fits {A : Matrix V V ℤ[X]} {Y : Matrix V K ℤ[X]}
    {H : Matrix K K ℤ[X]} {D : ℤ[X]} {d : ℕ} {b : ℝ}
    (ha : ∀ i j, Fits (A i j) 1 2)
    (hy : ∀ i j, Fits (Y i j) 0 1)
    (hh : ∀ i j, Fits (H i j) d b)
    (hd : Fits D d b) (I : Finset K) :
    Fits (detList A Y H D I) (Fintype.card V + Fintype.card K * d)
      ((Nat.factorial (Fintype.card V + Fintype.card K) : ℝ) *
        (2 ^ Fintype.card V * (((Fintype.card K : ℝ) + 1) * b) ^ Fintype.card K)) := by
  let E : V ⊕ K → ℕ := Sum.elim (fun _ => 1) (fun _ => d)
  let B : V ⊕ K → ℝ := Sum.elim (fun _ => 2) (fun _ => ((Fintype.card K : ℝ) + 1) * b)
  let M := fromCols (fromRows A Yᵀ)
    (pickCols (fromRows (Y * H) (D • (1 : Matrix K K ℤ[X]))) (fromRows (D • Y) 0) I)
  have hb : 0 ≤ b := hd.nonneg
  have hle : b ≤ ((Fintype.card K : ℝ) + 1) * b := by
    rw [add_mul, one_mul]
    exact le_add_of_nonneg_left (by positivity)
  have hm : ∀ i j, Fits (M i j) (E j) (B j) := by
    rintro (i | i) (j | j)
    · exact ha i j
    · simp only [M, fromCols_apply_inr, pickCols, of_apply, fromRows_apply_inl,
        Matrix.smul_apply, smul_eq_mul, E, B, Sum.elim_inr]
      split
      · exact (hd.mul (hy i j)).mono (by simp) (by simpa using hle)
      · rw [Matrix.mul_apply]
        have hs : Fits (∑ k, Y i k * H k j) d
            ((Finset.univ : Finset K).card * b) := by
          apply Fits.sum
          intro k _
          simpa using (hy i k).mul (hh k j)
        apply hs.mono le_rfl
        rw [Finset.card_univ, add_mul, one_mul]
        exact le_add_of_nonneg_right hb
    · exact (hy j i).mono (Nat.zero_le _) (by norm_num [B])
    · simp only [M, fromCols_apply_inr, pickCols, of_apply, fromRows_apply_inr,
        Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, Matrix.one_apply, E, B,
        Sum.elim_inr]
      split
      · exact Fits.zero (hb.trans hle)
      · split
        · rw [mul_one]
          exact hd.mono le_rfl hle
        · rw [mul_zero]
          exact Fits.zero (hb.trans hle)
  simpa [E, B, M, detList, pencil, Fintype.prod_sum_type, Fintype.sum_sum_type] using Fits.det hm

omit [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K] in
theorem incidence_fits (s : K → Set V) (i : V) (j : K) :
    Fits (((incidence s).map C) i j) 0 1 := by
  simp only [Matrix.map_apply, incidence, of_apply, marks]
  split <;> constructor <;> simp

omit [Fintype V] in
theorem charmatrix_fits (G : SimpleGraph V) (i j : V) :
    Fits (((X : ℤ[X]) • (1 : Matrix V V ℤ[X]) - (G.adjMatrix ℤ).map C) i j) 1 2 := by
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    Matrix.map_apply, SimpleGraph.adjMatrix_apply, show (2 : ℝ) = 1 + 1 by norm_num]
  apply Fits.sub
  · split <;> constructor <;> simp
  · split <;> constructor <;> simp

theorem Marked.code_fits (P : Marked V K) {H : KernelData K} {d : ℕ} {b : ℝ}
    (hh : ∀ i j, Fits (H.num i j) d b)
    (hd : Fits H.den d b) (I : Finset K) :
    Fits (Marked.code H P I) (Fintype.card V + Fintype.card K * d)
      ((Nat.factorial (Fintype.card V + Fintype.card K) : ℝ) *
        (2 ^ Fintype.card V * (((Fintype.card K : ℝ) + 1) * b) ^ Fintype.card K)) :=
  detList_fits (charmatrix_fits P.graph) (incidence_fits P.sets) hh hd I

end ConnectedDS
