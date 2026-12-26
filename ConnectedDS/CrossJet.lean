module

public import ConnectedDS.PeelMarks
public import ConnectedDS.PadGraph
public import ConnectedDS.Identification
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Cells

namespace Pads
variable {X I K J W W' : Type}

variable {P P' : Marked X K} {T T' : Marked I K} {Z Z' : J → Set I}
  [Fintype I] [Fintype X] [Fintype K]

omit [Fintype I] [Fintype X] [Fintype K] in
theorem glue_first (P : Marked X K) (T : Marked I K) (Z : J → Set I) (i : K) :
    Input.col (glue P T Z) (.inl i) = Sum.elim (Input.col P i) 0 := by
  funext v;cases v <;> simp [Input.col,Input.vec,glue]

theorem glue_walk (P : Marked X K) (Z : J → Set I) (h : T.DisjointMarks) (i : K) :
    Input.nextCol (glue P T Z) (.inl i) = Sum.elim (Input.nextCol P i)
      (incidence T.sets *ᵥ ((incidence P.sets)ᵀ *ᵥ Input.col P i)) := by
  rw [Input.nextCol,glue_first]
  change (join _ _ _ _).adjMatrix ℤ *ᵥ _ = _
  rw [join_matrix _ _ _ _ h,fromBlocks_mulVec]
  simp [Input.nextCol,← mulVec_mulVec]

omit [Fintype K] in
theorem dot_elim (x y : X → ℤ) (z u : I → ℤ) :
    Sum.elim x z ⬝ᵥ Sum.elim y u = x ⬝ᵥ y + z ⬝ᵥ u := by
  simp [dotProduct,Fintype.sum_sum_type]

omit [Fintype X] in
theorem cross_eq (dg : (incidence T.sets)ᵀ * incidence T.sets =
    (incidence T'.sets)ᵀ * incidence T'.sets) (x y : K → ℤ) :
    incidence T.sets *ᵥ x ⬝ᵥ (incidence T.sets *ᵥ y) =
      incidence T'.sets *ᵥ x ⬝ᵥ (incidence T'.sets *ᵥ y) := by
  rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,dg,
    ← mulVec_mulVec,mulVec_transpose,← dotProduct_mulVec]

theorem exterior_moments (h : T.DisjointMarks) (h' : T'.DisjointMarks)
    (dg : (incidence T.sets)ᵀ * incidence T.sets =
      (incidence T'.sets)ᵀ * incidence T'.sets)
    (hm : Input.EqualMoments (glue P T Z) (glue P' T' Z') 2) :
    Input.EqualMoments P P' 2 := by
  have h0 (i j : K) : Input.col P i ⬝ᵥ Input.col P j = Input.col P' i ⬝ᵥ Input.col P' j := by
    have hh := hm.zero (.inl i) (.inl j)
    simpa only [glue_first,dot_elim,zero_dotProduct,add_zero] using hh
  apply of_pairs h0
  · intro i j
    have hh := hm.one (.inl i) (.inl j)
    simpa only [glue_first,glue_walk _ _ h,glue_walk _ _ h',dot_elim,zero_dotProduct,add_zero] using hh
  · intro i j
    have hg (k : K) : (incidence P.sets)ᵀ *ᵥ Input.col P k = (incidence P'.sets)ᵀ *ᵥ Input.col P' k :=
      funext fun z => h0 z k
    have hh := hm.two (.inl i) (.inl j)
    rw [glue_walk _ _ h,glue_walk _ _ h,glue_walk _ _ h',glue_walk _ _ h',dot_elim,dot_elim,
      hg,hg,cross_eq dg] at hh
    exact add_right_cancel hh

end Pads

end Cells
end ConnectedDS
