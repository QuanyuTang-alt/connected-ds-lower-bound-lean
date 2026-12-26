module

public import ConnectedDS.Nullity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Module Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Patterns
variable {I F : Type} [Field F] [Fintype I]

theorem columns (A : Matrix I I F) :
    ∃ s : Finset I, s.card = A.rank ∧
      ∃ C : Matrix ↥s I F, A.submatrix id Subtype.val * C = A := by
  have he : LinearIndepOn F A.col ∅ := by simp
  obtain ⟨u,_,_,hu,hi⟩ := exists_linearIndepOn_extension he (Set.empty_subset Set.univ)
  obtain ⟨s,rfl⟩ : ∃ s : Finset I, (s : Set I) = u := ⟨u.toFinset,by simp⟩
  let B := A.submatrix id (Subtype.val : ↥s → I)
  have hb : Set.range B.col = A.col '' (s : Set I) := by
    ext x
    exact ⟨fun ⟨j,hj⟩ => ⟨j,j.2,hj⟩, fun ⟨i,hi,hx⟩ => ⟨⟨i,hi⟩,hx⟩⟩
  rw [Set.image_univ,← hb] at hu
  have hs : Submodule.span F (Set.range B.col) = Submodule.span F (Set.range A.col) :=
    le_antisymm (Submodule.span_mono (hb ▸ Set.image_subset_range _ _)) (Submodule.span_le.mpr hu)
  have hc : s.card = A.rank := by
    have hl : LinearIndependent F B.col := hi
    rw [← finrank_span_range_col,← hs,finrank_span_eq_card hl,Fintype.card_coe]
  have hw (j : I) : ∃ w, B *ᵥ w = A.col j := by
    change A.col j ∈ B.mulVecLin.range
    rw [range_mulVecLin]
    exact hu (Set.mem_range_self _)
  choose w hw using hw
  refine ⟨s,hc,Matrix.of fun i j => w j i,?_⟩
  ext i j
  exact congrFun (hw j) i

theorem principal [DecidableEq I] (A : Matrix I I F) (h : Aᵀ = A) :
    ∃ s : Finset I, s.card = A.rank ∧
      let f := (Subtype.val : ↥s → I)
      let B := A.submatrix id f
      let P := A.submatrix f f
      P.det ≠ 0 ∧ P.det • A = B * P.adjugate * Bᵀ := by
  obtain ⟨s,hc,C,hC⟩ := columns A
  let f := (Subtype.val : ↥s → I)
  let B := A.submatrix id f
  let P := A.submatrix f f
  change B * C = A at hC
  have hp : P * C = Bᵀ := by
    ext i j
    exact (congrArg (fun M => M (f i) j) hC).trans
      (congrArg (fun M => M (f i) j) h).symm
  have hr : A.rank ≤ P.rank := calc
    A.rank = (B * C).rank := congrArg _ hC.symm
    _ ≤ B.rank := rank_mul_le_left _ _
    _ = Bᵀ.rank := (rank_transpose B).symm
    _ = (P * C).rank := congrArg _ hp.symm
    _ ≤ P.rank := rank_mul_le_left _ _
  refine ⟨s,hc,null_det.mp ?_,?_⟩
  · change nullity P = 0
    have hh := rank_null P
    rw [Fintype.card_coe] at hh
    omega
  · change P.det • A = B * P.adjugate * Bᵀ
    rw [← hp,← Matrix.mul_assoc,Matrix.mul_assoc B P.adjugate,
      adjugate_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hC]

end Patterns
end ConnectedDS
