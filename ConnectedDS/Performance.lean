module

public import ConnectedDS.Gain
public import ConnectedDS.Trip
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Filter
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Cells

variable {V W I J K : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [DecidableEq K]
set_option linter.unusedSectionVars false

@[expose] def Performs (A : Matrix V V ℝ) (Y : Matrix V K ℝ) (p : ℝ → ℝ)
    (f : ℝ → K → ℝ) :=
  ∀ᶠ t in atTop, (shift A t).det = p t ∧ compression (shift A t) Y = diagonal (f t)

theorem shift_pull (A : Matrix V V ℝ) (t : ℝ) (e : W ≃ V) :
    shift (A.submatrix e e) t = (shift A t).submatrix e e := by
  ext i j;by_cases h : i = j <;> simp [shift,h]

theorem Performs.pull {A : Matrix V V ℝ} {Y : Matrix V K ℝ} {p f}
    (h : Performs A Y p f) (e : W ≃ V) :
    Performs (A.submatrix e e) (Y.submatrix e id) p f := by
  unfold Performs at *
  filter_upwards [h] with t ht
  rw [shift_pull,det_submatrix_equiv_self,compression,pair_reindex]
  exact ht

@[expose] def hit (x : V → ℝ) (o : Option K) : Matrix V K ℝ :=
  Matrix.of fun v k => (4:ℝ)⁻¹ * x v * ind (o = some k)

theorem hit_col (x : V → ℝ) (o : Option K) (k : K) :
    (hit x o).col k = ((4:ℝ)⁻¹ * ind (o = some k)) • x := by
  funext v;simp [Matrix.col,hit];ring

theorem hit_eq (A : Matrix V V ℝ) (x : V → ℝ) (o : Option K) :
    compression A (hit x o) = diagonal (fun k => responseAt A x / 16 * ind (o = some k)) := by
  ext i j
  rw [compression,← dot_column,hit_col,hit_col,mulVec_smul,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,smul_eq_mul,diagonal_apply]
  by_cases hi : o = some i
  · subst o
    by_cases hj : i = j <;> simp [responseAt,hj]; ring
  · simp [hi]

theorem hit_performs {A : Matrix I J ℝ} {x : I → ℝ} {p f}
    (h : Realized A x p f) (o : Option K) :
    Performs (signedLevels A) (hit (levelZero (Sum.elim x 0)) o)
      (fun t => ev t p) (fun t k => gain A x t * ind (o = some k)) := by
  unfold Realized at h
  unfold Performs
  filter_upwards [h] with t ht
  exact ⟨ht.1,hit_eq _ _ _⟩

end Cells
end ConnectedDS
