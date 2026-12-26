module

public import ConnectedDS.Nullity
public import ConnectedDS.FiberCount
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Module
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Grid
variable {I J F D : Type} [Fintype I] [Field F] [Fintype D]

theorem pivot (A : Matrix J I F) :
    ∃ s : Set I, Fintype.card s = A.rank ∧
      Function.Injective ((A.submatrix id (Subtype.val : s → I)).mulVec) := by
  have he : LinearIndepOn F A.col ∅ := by simp
  obtain ⟨s,_,_,hu,hi⟩ := exists_linearIndepOn_extension he (Set.empty_subset Set.univ)
  let B := A.submatrix id (Subtype.val : s → I)
  have hb : Set.range B.col = A.col '' s := by
    ext x
    exact ⟨fun ⟨j,hj⟩ => ⟨j,j.2,hj⟩, fun ⟨i,hi,hx⟩ => ⟨⟨i,hi⟩,hx⟩⟩
  rw [Set.image_univ,← hb] at hu
  have hs : Submodule.span F (Set.range B.col) = Submodule.span F (Set.range A.col) :=
    le_antisymm (Submodule.span_mono (hb ▸ Set.image_subset_range _ _)) (Submodule.span_le.mpr hu)
  have hl : LinearIndependent F B.col := hi
  refine ⟨s,?_,mulVec_injective_iff.mpr hl⟩
  rw [← finrank_span_range_col,← hs,finrank_span_eq_card hl]

theorem restrict_mul (A : Matrix J I F) (s : Set I) (x : I → F)
    (h : ∀ i ∉ s, x i = 0) :
    A.submatrix id (Subtype.val : s → I) *ᵥ (x ∘ Subtype.val) = A *ᵥ x := by
  funext j
  rw [mulVec,dotProduct,mulVec,dotProduct,← (Equiv.sumCompl (· ∈ s)).sum_comp
    (fun i => A j i * x i),Fintype.sum_sum_type]
  have hz : ∑ i : {i // i ∉ s}, A j i * x i = 0 :=
    sum_eq_zero fun i _ => by rw [h i i.2,mul_zero]
  exact (congrArg (fun t => (∑ i : s, A j i * x i) + t) hz).trans
    (add_zero _) |>.symm

theorem affine (A : Matrix J I F) {ι : D → F} (hi : Function.Injective ι)
    (S : Finset (I → D)) (h : ∀ x ∈ S, ∀ y ∈ S, A *ᵥ (ι ∘ x) = A *ᵥ (ι ∘ y)) :
    S.card * Fintype.card D ^ A.rank ≤ Fintype.card (I → D) := by
  obtain ⟨s,hs,hp⟩ := pivot A
  let f (x : I → D) := x ∘ (Subtype.val : {i // i ∉ s} → I)
  have hh : Set.InjOn f S := by
    intro x hx y hy he
    have eq (i : I) (hi : i ∉ s) : x i = y i := congrFun he ⟨i,hi⟩
    let z := (ι ∘ x) - (ι ∘ y)
    have hz (i : I) (hi : i ∉ s) : z i = 0 := by simp [z,eq i hi]
    have hv : z ∘ (Subtype.val : s → I) = 0 := hp (by
      rw [restrict_mul A s z hz,mulVec_zero,mulVec_sub,h x hx y hy,sub_self])
    funext i
    by_cases hic : i ∈ s
    · exact hi (sub_eq_zero.mp (congrFun hv ⟨i,hic⟩))
    · exact eq i hic
  have hc := (card_image_of_injOn hh).symm.trans_le (card_le_univ _)
  have ha := Fintype.card_congr (Equiv.sumCompl (· ∈ s))
  rw [Fintype.card_sum] at ha
  rw [Fintype.card_fun,← ha,add_comm,pow_add,← hs]
  rw [Fintype.card_fun] at hc
  exact Nat.mul_le_mul_right _ hc

end Grid
end ConnectedDS
