module

public import ConnectedDS.MarkShift
public import ConnectedDS.SpectralBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Polynomial
open scoped Classical
noncomputable section
namespace ConnectedDS

variable {V W K : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype K]

omit [Fintype V] [DecidableEq V] in
theorem hermitian_graph (G : SimpleGraph V) : (realAdj G).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (symm_realAdj G)

namespace Marked

/-- One side of the multiplicity inequality uses only disjointness. -/
theorem order_lower (P : Marked V K) {Z : Marked W K} (hd : Z.DisjointMarks) (t : ℝ) :
    (overR (spectrum Z.graph)).rootMultiplicity t ≤
      (overR (spectrum (P.attach Z))).rootMultiplicity t + Fintype.card K := by
  rw [← char_realAdj,← char_realAdj]
  refine mult_bound (hermitian_graph _) (hermitian_graph _) t Z.colsᵀ.mulVecLin (rightIn V W)
    (fun x hx hz => ?_)
  rw [shift_ker_iff] at hx
  have e : (rightIn V W x) ∘ Sum.inl = 0 := rfl
  have f : (rightIn V W x) ∘ Sum.inr = x := rfl
  constructor
  · rw [shift_ker_iff, P.independent hd (rightIn V W x) (by rw [e,mulVec_zero]) (by rw [f]; exact hz),e,f,mulVec_zero]
    change Sum.elim (0 : V → ℝ) (realAdj Z.graph *ᵥ x) = _
    rw [hx]
    funext i
    cases i <;> simp [rightIn]
  · intro he
    exact congrArg (rightOut V W) he

/-- If the exterior is generating, only two sets of mark coordinates
are needed to bound the excess multiplicity of the join. -/
theorem order_upper {P : Marked V K} (hg : P.Generating) {Z : Marked W K}
    (hd : Z.DisjointMarks) (t : ℝ) :
    (overR (spectrum (P.attach Z))).rootMultiplicity t ≤
      (overR (spectrum Z.graph)).rootMultiplicity t + 2 * Fintype.card K := by
  rw [← char_realAdj,← char_realAdj, two_mul, ← Fintype.card_sum]
  let L := fromBlocks P.colsᵀ 0 0 Z.colsᵀ
  refine mult_bound (hermitian_graph _) (hermitian_graph _) t L.mulVecLin (rightOut V W)
    (fun x hx hz => ?_)
  change (fromBlocks P.colsᵀ 0 0 Z.colsᵀ) *ᵥ x = 0 at hz
  rw [fromBlocks_mulVec,zero_mulVec,zero_mulVec,zero_add,add_zero] at hz
  have hy : P.colsᵀ *ᵥ (x ∘ Sum.inl) = 0 :=
    funext (fun i => congrFun hz (Sum.inl i))
  have hu : Z.colsᵀ *ᵥ (x ∘ Sum.inr) = 0 :=
    funext (fun i => congrFun hz (Sum.inr i))
  rw [shift_ker_iff,P.independent hd _ hy hu] at hx
  constructor
  · rw [shift_ker_iff]
    exact funext (fun i => congrFun hx (Sum.inr i))
  · intro he
    have hi : P.adj *ᵥ (x ∘ Sum.inl) = t • (x ∘ Sum.inl) :=
      funext (fun i => congrFun hx (Sum.inl i))
    have h0 := generating_eigen hg hi hy
    funext i
    cases i with
    | inl i => exact congrFun h0 i
    | inr i => exact congrFun he i

end Marked
end ConnectedDS
