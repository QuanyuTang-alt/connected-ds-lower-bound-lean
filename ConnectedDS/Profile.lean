module

public import ConnectedDS.GramFormula
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Filter Polynomial
open scoped Classical
noncomputable section
namespace ConnectedDS

variable {I J W : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem response_reindex (A : Matrix I I ℝ) (x : I → ℝ) (e : J ≃ I) :
    responseAt (A.submatrix e e) (x ∘ e) = responseAt A x := by
  let X : Matrix I Unit ℝ := Matrix.of fun i _ => x i
  change responseAt _ ((X.submatrix e id).col ()) = responseAt A (X.col ())
  rw [response_column,response_column,compression,compression]
  exact congrArg (fun m : Matrix Unit Unit ℝ => m () ()) (pair_reindex A X X e)

theorem response_skip (A : Matrix I I ℝ) (D : Matrix J J ℝ)
    (hu : IsUnit (fromBlocks A 0 0 D).det) (x : J → ℝ) :
    responseAt (fromBlocks A 0 0 D) (Sum.elim 0 x) = responseAt D x := by
  have hs : (fromBlocks A 0 0 D).submatrix (Equiv.sumComm J I) (Equiv.sumComm J I) =
      fromBlocks D 0 0 A := fromBlocks_submatrix_sum_swap_sum_swap _ _ _ _
  rw [← response_reindex _ _ (Equiv.sumComm J I),hs]
  have he : Sum.elim (0 : I → ℝ) x ∘ Equiv.sumComm J I = Sum.elim x 0 := by
    funext i
    cases i <;> rfl
  rw [he]
  rw [← det_submatrix_equiv_self (Equiv.sumComm J I),
    hs] at hu
  exact response_keep (S := 0) (Matrix.mul_zero A) (by simp) hu x

/-- A determinant and a marked quadratic form for a one-column input. -/
@[expose] def Profile (A : ℝ → Matrix I I ℝ) (v : I → ℝ) (p : ℤ[X]) (f : ℝ → ℝ) : Prop :=
  ∀ᶠ t : ℝ in atTop, (A t).det = ev t p ∧ responseAt (A t) v = f t

theorem Profile.reindex {A : ℝ → Matrix I I ℝ} {v : I → ℝ} {p : ℤ[X]} {f : ℝ → ℝ}
    (h : Profile A v p f) (e : J ≃ I) :
    Profile (fun t => (A t).submatrix e e) (v ∘ e) p f := by
  filter_upwards [h] with t ht
  rw [det_submatrix_equiv_self,response_reindex]
  exact ht

omit [Fintype I] [Fintype J] in
theorem gram_reindex (G : Matrix I I ℝ) (e : J ≃ I) (t : ℝ) :
    (gramPencil G t).submatrix e e = gramPencil (G.submatrix e e) t := by
  change ev t PathPoly.Y • (1 : Matrix I I ℝ).submatrix e e -
    ev t PathPoly.T • G.submatrix e e = _
  rw [submatrix_one_equiv]
  rfl

open PathPoly

theorem Profile.levels {A : Matrix I J ℝ} {x : I → ℝ} {p : ℤ[X]} {f : ℝ → ℝ}
    (h : Profile (gramPencil (A * Aᵀ)) x p f) (hle : Fintype.card I ≤ Fintype.card J) :
    Profile (shift (signedLevels A)) (levelZero (Sum.elim x 0))
      (p * U^(Fintype.card J - Fintype.card I)) (fun t => ev t U * ev t tau * f t) := by
  filter_upwards [h,gram_formula A hle] with t hp hv
  rw [hv.1,hv.2,hp.1,hp.2,map_mul,map_pow]
  exact ⟨rfl,rfl⟩

end ConnectedDS
