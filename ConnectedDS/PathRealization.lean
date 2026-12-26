module

public import ConnectedDS.PrivateRows
public import ConnectedDS.FixedLinks
public import ConnectedDS.PathProfile
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Filter Polynomial
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Scheme
open PathPoly
variable {S : Scheme}

abbrev steps (S : Scheme) := S.B*(S.d*S.g+1)
abbrev PathRows (S : Scheme) := Fin S.steps × Unit
abbrev PathCols (S : Scheme) := (Fin S.B × S.PrivateCol) ⊕ (Fixed.Slot S.steps × Fin 3)

@[expose] def longPath (S : Scheme) (h : 1024 ≤ S.g) (u : Word S.g S.d S.B) :
    Matrix (Fin S.steps) S.PathCols ℝ :=
  fromCols (S.privateArray h u) (Fixed.path S.steps)

theorem longPath_sign (h : 1024 ≤ S.g) (u : Word S.g S.d S.B) (i : Fin S.steps) (j : S.PathCols) :
    SignValue (S.longPath h u i j) := by
  cases j with
  | inl a => exact stacked_signed (private_signed h u) _ _
  | inr b => exact Fixed.incident_signed _ _

theorem longPath_gram (h : 1024 ≤ S.g) (u : Word S.g S.d S.B) (i j : Fin S.steps) :
    let A := S.longPath h u
    (A*Aᵀ) i j = (scalar (Word.entry u)).adj (i,()) (j,()) := by
  dsimp only [longPath]
  rw [gram_append,Matrix.add_apply,private_gram h u,Fixed.path_gram,scalar_adj]
  unfold need
  split_ifs <;> first | ring1 | omega

@[expose] def pathRect (S : Scheme) (h : 1024 ≤ S.g) (u : Word S.g S.d S.B) (cut : Bool) :
    Matrix S.PathRows S.PathCols ℝ :=
  Matrix.of fun i j => if cut = true ∧ i.1.val = 0 then 0 else S.longPath h u i.1 j

theorem pathRect_sign (h : 1024 ≤ S.g) (u : Word S.g S.d S.B) (cut : Bool)
    (i : S.PathRows) (j : S.PathCols) : SignValue (S.pathRect h u cut i j) := by
  simp only [pathRect,of_apply]
  split
  · exact SignValue.zero
  · exact longPath_sign _ _ _ _

theorem pathRect_gram (h : 1024 ≤ S.g) (u : Word S.g S.d S.B) (cut : Bool) :
    let A := S.pathRect h u cut
    A*Aᵀ = pathMatrix (Word.entry u) cut := by
  ext ⟨i,⟨⟩⟩ ⟨j,⟨⟩⟩
  simp only [pathMatrix,of_apply,← longPath_gram h u,Matrix.mul_apply,transpose_apply,pathRect]
  by_cases hi : cut = true ∧ i.val = 0
  · simp [hi.1,hi.2]
  by_cases hj : cut = true ∧ j.val = 0
  · simp [hj.1,hj.2]
  simp only [hi,hj,and_or_left,false_or,↓reduceIte]

theorem path_card (S : Scheme) :
    Fintype.card S.PathRows = S.n ∧ Fintype.card S.PathCols = 7*S.n := by
  simp [PathRows,PathCols,steps,PrivateCol,Rectangle.Cols,Fixed.Slot,n]
  ring

end Scheme
end ConnectedDS
