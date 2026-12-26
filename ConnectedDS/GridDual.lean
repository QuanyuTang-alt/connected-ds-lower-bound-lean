module

public import ConnectedDS.Grid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Module Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Grid
variable {I D F : Type} [Fintype I] [Fintype D] [Field F] {ι : D → F}

theorem annihilate (W : Submodule F (I → F)) (hi : Function.Injective ι)
    (S : Finset (I → D)) (h : ∀ x ∈ S, ∀ w ∈ W, w ⬝ᵥ (ι ∘ x) = 0) :
    S.card * Fintype.card D ^ finrank F W ≤ Fintype.card (I → D) := by
  let b := Module.finBasis F W
  let B : Matrix (Fin (finrank F W)) I F := Matrix.of fun i j => b i |>.val j
  have hl : LinearIndependent F Bᵀ.col :=
    b.linearIndependent.map' W.subtype (LinearMap.ker_eq_bot.mpr W.subtype_injective)
  have hr : B.rank = finrank F W := by
    rw [← rank_transpose,← finrank_span_range_col,finrank_span_eq_card hl,Fintype.card_fin]
  rw [← hr]
  have hz (x : I → D) (hx : x ∈ S) : B *ᵥ (ι ∘ x) = 0 :=
    funext fun i => h x hx _ (b i).property
  exact affine B hi S (fun x hx y hy => (hz x hx).trans (hz y hy).symm)

theorem hyperplane (hi : Function.Injective ι) {v : I → F} (hv : v ≠ 0)
    (S : Finset (I → D)) (h : ∀ x ∈ S, v ⬝ᵥ (ι ∘ x) = 0) :
    S.card * Fintype.card D ≤ Fintype.card (I → D) := by
  have hh := annihilate (Submodule.span F {v}) hi S (by
    intro x hx w hw
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [smul_dotProduct,h x hx,smul_zero])
  rwa [finrank_span_singleton hv,pow_one] at hh

theorem dodge {J : Type} (hi : Function.Injective ι)
    (T : Finset J) (v : J → I → F) (hv : ∀ j ∈ T, v j ≠ 0)
    (hd : T.card < Fintype.card D) :
    ∃ x : I → D, ∀ j ∈ T, v j ⬝ᵥ (ι ∘ x) ≠ 0 := by
  let S (j : J) := univ.filter (fun x : I → D => v j ⬝ᵥ (ι ∘ x) = 0)
  have h0 : 0 < Fintype.card D := lt_of_le_of_lt (Nat.zero_le _) hd
  have ht := union_bound (b := Fintype.card D) T S (fun j hj =>
    hyperplane hi (hv j hj) (S j) fun _ hx => (mem_filter.mp hx).2)
  by_contra! hh
  have he : T.biUnion S = univ := eq_univ_of_forall (fun x => by
    obtain ⟨j,hj,h⟩ := hh x
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
  have ht' : (T.biUnion S).card * Fintype.card D ≤ T.card * Fintype.card (I → D) := by
    convert! ht using 1
    congr!
  rw [he,card_univ,mul_comm] at ht'
  let _ := Fintype.card_pos_iff.mp h0
  exact hd.not_ge (Nat.le_of_mul_le_mul_right ht' Fintype.card_pos)

end Grid
end ConnectedDS
