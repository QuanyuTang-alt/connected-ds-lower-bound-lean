module

public import ConnectedDS.PathArray
public import ConnectedDS.BlockRows
public import ConnectedDS.WordPath
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Scheme
open Rectangle
variable {S : Scheme}

abbrev PathSlot (S : Scheme) := Fin (S.d*S.g+1)
abbrev PrivateCol (S : Scheme) := Unit ⊕ Cols S.d S.g Unit

@[expose] def pathIndex (S : Scheme) : S.PathSlot → Unit ⊕ Rectangle.Rows S.d S.g Unit :=
  Fin.cases (.inl ()) (fun i => .inr (pos i,()))

@[expose] def privateBlock (S : Scheme) (h : 1024 ≤ S.g) (u : Word S.g S.d S.B)
    (b : Fin S.B) : Matrix S.PathSlot S.PrivateCol ℝ :=
  (fromBlocks (1 : Matrix Unit Unit ℝ) 0 0 ((S.pathArray h).block u b)).submatrix S.pathIndex id

theorem private_signed (h : 1024 ≤ S.g) (u : Word S.g S.d S.B) (b : Fin S.B)
    (i : S.PathSlot) (j : S.PrivateCol) : SignValue (S.privateBlock h u b i j) := by
  rw [privateBlock,submatrix_apply,id_eq]
  cases S.pathIndex i <;> cases j
  · exact SignValue.diag () ()
  · exact SignValue.zero
  · exact SignValue.zero
  · exact (S.pathArray h).array_signed _ _

@[expose] def need (a : ℤ) : ℝ := 1 + 3*a - 6

theorem private_block_gram (h : 1024 ≤ S.g) (u : Word S.g S.d S.B)
    (b : Fin S.B) (i l : S.PathSlot) :
    let D := S.privateBlock h u b
    (D * Dᵀ) i l = if i = l then need (Word.slot u b i) else 0 := by
  dsimp only [privateBlock]
  rw [gram_pull,submatrix_apply,fromBlocks_transpose,fromBlocks_multiply]
  cases i using Fin.cases <;> cases l using Fin.cases <;>
    simp [pathIndex,block_gram,path_form,Word.slot,need,pos,-finProdFinEquiv_symm_apply]
  all_goals first | ring1 | (intro h';exact ((Fin.succ_ne_zero _) h'.symm).elim) | split_ifs <;> ring1

@[expose] def privateArray (S : Scheme) (h : 1024 ≤ S.g) (u : Word S.g S.d S.B) :
    Matrix (Fin (S.B*(S.d*S.g+1))) (Fin S.B × S.PrivateCol) ℝ :=
  (stacked (S.privateBlock h u)).submatrix finProdFinEquiv.symm id

theorem private_gram (h : 1024 ≤ S.g) (u : Word S.g S.d S.B)
    (i l : Fin (S.B*(S.d*S.g+1))) :
    let D := S.privateArray h u
    (D * Dᵀ) i l = if i = l then need (Word.entry u i) else 0 := by
  dsimp only [privateArray]
  erw [gram_pull,submatrix_apply,stacked_gram,private_block_gram h u]
  let e : Fin (S.B*(S.d*S.g+1)) ≃ Fin S.B × S.PathSlot := finProdFinEquiv.symm
  by_cases he : i = l
  · subst l; simp [Word.entry]
  by_cases hx : (e i).1 = (e l).1
  · have hy : (e i).2 ≠ (e l).2 := fun q => he (e.injective (Prod.ext hx q))
    unfold e at hx hy
    simp only [he,hx,hy,↓reduceIte]
  · unfold e at hx
    simp only [he,hx,↓reduceIte]

end Scheme
end ConnectedDS
