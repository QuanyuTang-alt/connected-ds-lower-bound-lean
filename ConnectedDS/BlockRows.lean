module

public import ConnectedDS.Rectangle
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

variable {B : ℕ} {I J H : Type} [Fintype J]

/-- Stack B rectangular arrays on disjoint column sets. -/
@[expose] def stacked (A : Fin B → Matrix I J ℝ) :
    Matrix (Fin B × I) (Fin B × J) ℝ :=
  Matrix.of fun x y => if x.1 = y.1 then A x.1 x.2 y.2 else 0

omit [Fintype J] in
theorem stacked_signed {A : Fin B → Matrix I J ℝ} (h : ∀ b i j, SignValue (A b i j))
    (x : Fin B × I) (y : Fin B × J) : SignValue (stacked A x y) := by
  simp only [stacked,Matrix.of_apply]
  split
  · exact h _ _ _
  · exact SignValue.zero

theorem stacked_gram (A : Fin B → Matrix I J ℝ) (x y : Fin B × I) :
    (stacked A * (stacked A)ᵀ) x y =
    if x.1 = y.1 then (A x.1 * (A x.1)ᵀ) x.2 y.2 else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_eq_single x.1]
  · simp only [stacked,of_apply,transpose_apply,↓reduceIte]
    by_cases he : x.1 = y.1
    · simp [he,Matrix.mul_apply]
    · simp [he,Ne.symm he]
  · intro b _ hb
    simp [stacked,Ne.symm hb]
  · simp

theorem gram_pull (A : Matrix I J ℝ) (f : H → I) :
    A.submatrix f id * (A.submatrix f id)ᵀ = (A * Aᵀ).submatrix f f := by
  ext
  rfl

theorem gram_pull_col [Fintype H] (A : Matrix I J ℝ) (e : H ≃ J) :
    A.submatrix id e * (A.submatrix id e)ᵀ = A * Aᵀ := by
  rw [transpose_submatrix,submatrix_mul_equiv,submatrix_id_id]

theorem gram_append [Fintype H] (A : Matrix I J ℝ) (B : Matrix I H ℝ) :
    fromCols A B * (fromCols A B)ᵀ = A*Aᵀ + B*Bᵀ := by
  rw [transpose_fromCols,fromCols_mul_fromRows]

namespace Rectangle
variable {g d : ℕ} {C : Type} [Fintype C]

@[expose] def pos (x : Fin (d*g)) : Fin d × Fin g := finProdFinEquiv.symm x

@[expose] def packed (R : Rectangle g d I C) (u : Word g d B) :
    Matrix (Fin (B*(d*g)) × I) (Fin B × Cols d g C) ℝ :=
  (stacked (R.block u)).submatrix
    (fun x => let y := finProdFinEquiv.symm x.1
              (y.1,pos y.2,x.2)) id

theorem packed_gram (R : Rectangle g d I C) (u : Word g d B)
    (x y : Fin (B*(d*g))) (i j : I) :
    (R.packed u * (R.packed u)ᵀ) (x,i) (y,j) =
      if x = y then R.form (Word.symbol u x) i j else 0 := by
  rw [packed,gram_pull,submatrix_apply,stacked_gram,block_gram]
  simp only [pos,Word.symbol]
  by_cases hxy : x = y
  · simp [hxy]
  let e : Fin (B*(d*g)) ≃ Fin B × Fin (d*g) := finProdFinEquiv.symm
  by_cases he : (e x).1 = (e y).1
  · have ht : finProdFinEquiv.symm (e x).2 ≠ finProdFinEquiv.symm (e y).2 :=
      fun h => hxy (e.injective (Prod.ext he (finProdFinEquiv.symm.injective h)))
    unfold e at he ht
    simp only [he,ht,hxy,↓reduceIte]
  · unfold e at he
    simp only [he,hxy,↓reduceIte]

end Rectangle
end ConnectedDS
