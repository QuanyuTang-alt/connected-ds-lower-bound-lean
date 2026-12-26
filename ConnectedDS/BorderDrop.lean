module

public import ConnectedDS.Nullity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Module
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Border
variable {I F : Type} [Field F] [Fintype I] {A : Matrix I I F} {x : I → F} {a : F}

@[expose] def Hits (A : Matrix I I F) (x : I → F) :=
  ∃ v, A *ᵥ v = 0 ∧ v ⬝ᵥ x ≠ 0

theorem border_eqs {y : I ⊕ Unit → F} (hy : oneMore A x a *ᵥ y = 0) :
    A *ᵥ (y ∘ Sum.inl) + y (.inr ()) • x = 0 ∧
    x ⬝ᵥ (y ∘ Sum.inl) + a*y (.inr ()) = 0 := by
  rw [oneMore,grow,fromBlocks_mulVec] at hy
  constructor
  · funext i
    have h := congrFun hy (Sum.inl i)
    simpa [mulVec,dotProduct,mul_comm] using h
  · have h := congrFun hy (Sum.inr ())
    simpa [mulVec,dotProduct] using h

theorem Hits.project (hx : Hits A x) (hs : Aᵀ = A) {y : I ⊕ Unit → F}
    (hy : oneMore A x a *ᵥ y = 0) :
    y (.inr ()) = 0 ∧ A *ᵥ (y ∘ Sum.inl) = 0 ∧ (y ∘ Sum.inl) ⬝ᵥ x = 0 := by
  obtain ⟨v,hv,hn⟩ := hx
  obtain ⟨hl,hr⟩ := border_eqs hy
  have ht := congrArg (fun u => v ⬝ᵥ u) hl
  simp only [dotProduct_add,dotProduct_mulVec,← mulVec_transpose,hs,hv,zero_dotProduct,
    zero_add,dotProduct_smul,smul_eq_mul,dotProduct_zero] at ht
  have h0 := (mul_eq_zero.mp ht).resolve_right hn
  rw [h0,zero_smul,add_zero] at hl
  rw [h0,mul_zero,add_zero,dotProduct_comm] at hr
  exact ⟨h0,hl,hr⟩

theorem Hits.drop (hx : Hits A x) (hs : Aᵀ = A) (a : F) :
    nullity (oneMore A x a) < nullity A := by
  let V := LinearMap.ker (oneMore A x a).mulVecLin
  let W := LinearMap.ker A.mulVecLin
  have ht (y : V) := hx.project hs (y := y.val) (a := a) y.property
  let f : V →ₗ[F] W := {
    toFun y := ⟨y.val ∘ Sum.inl,(ht y).2.1⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have hi : Function.Injective f := by
    intro y z he
    refine Subtype.ext (funext ?_)
    rintro (i|⟨⟩)
    · exact congrFun (congrArg Subtype.val he) i
    · exact (ht y).1.trans (ht z).1.symm
  have hn : ¬ Function.Surjective f := by
    obtain ⟨v,hv,hx⟩ := hx
    intro hu
    obtain ⟨y,hy⟩ := hu ⟨v,hv⟩
    have he : y.val ∘ Sum.inl = v := congrArg Subtype.val hy
    exact hx (he ▸ (ht y).2.2)
  exact lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective hi)
    (fun he => hn ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi))

end Border
end ConnectedDS
