module

public import ConnectedDS.TripTurn
public import ConnectedDS.Plug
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

variable {V K J W X I : Type}

set_option linter.unusedSectionVars false
variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype J] [Fintype I] [DecidableEq I]
  {A A' M : Matrix V V ℝ} {E : Matrix V I ℝ} {D D' : Matrix I I ℝ}
  {Y Y' : Matrix V J ℝ}

@[expose] def island (A : Matrix V V ℝ) (Y : Matrix V J ℝ) (H : Matrix W W ℝ)
    (Z : Matrix W J ℝ) := fromBlocks A (Y*Zᵀ) (Z*Yᵀ) H

@[expose] def widen (W : Type) (E : Matrix V I ℝ) := fromRows E (0 : Matrix W I ℝ)

@[expose] def extendTurn (W : Type) [DecidableEq W] (M : Matrix V V ℝ) :=
  fromBlocks M (0 : Matrix V W ℝ) 0 (1 : Matrix W W ℝ)

theorem Sector.island {H : Matrix W W ℝ} (h : Sector A E D) (hy : Eᵀ * Y = 0)
    (hh : Hᵀ = H) (Z : Matrix W J ℝ) :
    Sector (Cells.island A Y H Z) (widen W E) D := by
  have he : Yᵀ * E = 0 := by simpa using congrArg Matrix.transpose hy
  refine ⟨?_,?_,?_⟩
  · simp [widen,transpose_fromRows,fromCols_mul_fromRows,h.orth]
  · simp [Cells.island,fromBlocks_transpose,h.sym,hh]
  · simp [Cells.island,widen,fromBlocks_mul_fromRows,fromRows_mul,h.act,
      Matrix.mul_assoc Z,he]

theorem island_mute (A : Matrix V V ℝ) (Y : Matrix V J ℝ) (H : Matrix W W ℝ)
    (Z : Matrix W J ℝ) (E : Matrix V I ℝ) (D : Matrix I I ℝ) :
    mute (island A Y H Z) (widen W E) D = island (mute A E D) Y H Z := by
  simp only [mute,widen,fromRows_mul,Matrix.zero_mul,transpose_fromRows,transpose_zero]
  ext (i|i) (j|j) <;> simp [island]

theorem Turn.island (h : Turn A A' M) (hy : M * Y = Y') (H : Matrix W W ℝ)
    (Z : Matrix W J ℝ) :
    Turn (Cells.island A Y H Z) (Cells.island A' Y' H Z) (extendTurn W M) := by
  have he : Y'ᵀ * M = Yᵀ := by
    rw [← hy,transpose_mul,Matrix.mul_assoc,show Mᵀ * M = 1 from h.iso,Matrix.mul_one]
  refine ⟨?_,?_⟩
  · simp [Rotation,extendTurn,fromBlocks_transpose,fromBlocks_multiply,
      show Mᵀ * M = 1 from h.iso,← fromBlocks_one]
  · simp [Cells.island,extendTurn,fromBlocks_multiply,h.act,Matrix.mul_assoc Z,he,
      ← Matrix.mul_assoc M Y,hy]

theorem island_top (Y : Matrix V K ℝ) (Z : Matrix W K ℝ) :
    (widen W E)ᵀ * fromRows Y Z = Eᵀ * Y := by
  simp [widen,transpose_fromRows,fromCols_mul_fromRows]

theorem extend_rows (Y : Matrix V K ℝ) (Z : Matrix W K ℝ) :
    extendTurn W M * fromRows Y Z = fromRows (M * Y) Z := by
  simp [extendTurn,fromBlocks_mul_fromRows]

end Cells
end ConnectedDS
