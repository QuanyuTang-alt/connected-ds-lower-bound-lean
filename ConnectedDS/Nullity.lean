module

public import ConnectedDS.IntegralSchur
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Module
open scoped Classical
noncomputable section
namespace ConnectedDS

variable {I J F : Type} [Field F] [Fintype I] [Fintype J]

@[expose] def nullity (A : Matrix I I F) := finrank F (LinearMap.ker A.mulVecLin)

theorem rank_null (A : Matrix I I F) : A.rank + nullity A = Fintype.card I := by
  simpa only [nullity,Matrix.finrank_range_mulVecLin,finrank_pi] using
    A.mulVecLin.finrank_range_add_finrank_ker

theorem null_le (A : Matrix I I F) : nullity A ≤ Fintype.card I := by
  have := rank_null A
  omega

theorem null_ker {A : Matrix I I F} : nullity A = 0 ↔ ∀ x, A *ᵥ x = 0 → x = 0 := by
  rw [nullity,Submodule.finrank_eq_zero]
  simp only [LinearMap.ker_eq_bot',mulVecLin_apply]

theorem null_det [DecidableEq I] {A : Matrix I I F} : nullity A = 0 ↔ A.det ≠ 0 := by
  rw [null_ker,Ne,← Matrix.exists_mulVec_eq_zero_iff]
  exact ⟨fun h ⟨x,hx,hz⟩ => hx (h x hz),fun h x hz => Classical.byContradiction (fun hn => h ⟨x,hn,hz⟩)⟩

theorem null_minor (A : Matrix I I F) (f : J → I) :
    nullity A + Fintype.card J ≤ nullity (A.submatrix f f) + Fintype.card I := by
  have := A.rank_submatrix_le f f
  have h1 := rank_null A
  have h2 := rank_null (A.submatrix f f)
  omega

theorem null_reindex (A : Matrix I I F) (f : J ≃ I) :
    nullity (A.submatrix f f) = nullity A := by
  have h := rank_null (A.submatrix f f)
  rw [rank_submatrix,Fintype.card_congr f] at h
  exact Nat.add_left_cancel (h.trans (rank_null A).symm)

namespace Border

@[expose] def oneMore {R : Type} [CommRing R] (A : Matrix I I R) (x : I → R) (a : R) :=
  grow A (replicateCol Unit x) (Matrix.of fun _ _ => a)

theorem null_grow (A : Matrix I I F) (Z : Matrix I J F) (D : Matrix J J F) :
    nullity (grow A Z D) ≤ nullity A + Fintype.card J := by
  have hh := null_minor (grow A Z D) (Sum.inl : I → I ⊕ J)
  rw [show (grow A Z D).submatrix Sum.inl Sum.inl = A by rfl,Fintype.card_sum] at hh
  omega

theorem null_up (A : Matrix I I F) (x : I → F) (a : F) :
    nullity (oneMore A x a) ≤ nullity A + 1 := by
  simpa [oneMore] using (null_grow A (replicateCol Unit x) (Matrix.of fun _ _ => a))

end Border
end ConnectedDS
