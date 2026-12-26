module

public import ConnectedDS.ProfileRank
public import ConnectedDS.GeneratingEigen
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Polynomial
open scoped Classical
noncomputable section
namespace ConnectedDS

variable {I J V W K : Type} [Fintype V] [DecidableEq V] [Fintype K]

theorem shift_ker_iff (A : Matrix V V ℝ) (t : ℝ) (x : V → ℝ) :
    shift A t *ᵥ x = 0 ↔ A *ᵥ x = t • x := by
  rw [shift,sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero,eq_comm]

@[expose] def rightIn (V W : Type) : (W → ℝ) →ₗ[ℝ] (V ⊕ W → ℝ) where
  toFun := Sum.elim 0
  map_add' x y := by funext i;cases i <;> simp
  map_smul' a x := by funext i;cases i <;> simp

@[expose] def rightOut (V W : Type) : (V ⊕ W → ℝ) →ₗ[ℝ] (W → ℝ) where
  toFun x := x ∘ Sum.inr
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[expose] def realAdj (G : SimpleGraph V) := (G.adjMatrix ℤ).map (Int.castRingHom ℝ)

theorem char_realAdj (G : SimpleGraph V) : (realAdj G).charpoly = overR (spectrum G) :=
  Matrix.charpoly_map _ _

omit [Fintype V] [DecidableEq V] in
theorem symm_realAdj (G : SimpleGraph V) : (realAdj G)ᵀ = realAdj G := by
  rw [realAdj,← Matrix.transpose_map]
  simp

namespace Marked

omit [Fintype V] [DecidableEq V] in
theorem real_attach (P : Marked V K) {Z : Marked W K} (hd : Z.DisjointMarks) :
    realAdj (P.attach Z) = fromBlocks P.adj (P.cols*Z.colsᵀ) (Z.cols*P.colsᵀ) Z.adj := by
  rw [realAdj, attach,join_matrix _ _ _ _ hd,fromBlocks_map, Matrix.map_mul,Matrix.map_mul]
  rfl

variable [Fintype W]

omit [DecidableEq V] in
theorem independent (P : Marked V K) {Z : Marked W K} (hd : Z.DisjointMarks)
    (x : V ⊕ W → ℝ) (hx : P.colsᵀ *ᵥ (x ∘ Sum.inl) = 0)
    (hy : Z.colsᵀ *ᵥ (x ∘ Sum.inr) = 0) :
    realAdj (P.attach Z) *ᵥ x =
      Sum.elim (P.adj *ᵥ (x ∘ Sum.inl)) (Z.adj *ᵥ (x ∘ Sum.inr)) := by
  rw [real_attach P hd,fromBlocks_mulVec,← mulVec_mulVec,← mulVec_mulVec,hy,hx,
    mulVec_zero,mulVec_zero,zero_add,add_zero]

end Marked
end ConnectedDS
