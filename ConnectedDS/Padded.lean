module

public import ConnectedDS.Grid
public import ConnectedDS.BlindRank
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Module Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Input
open Walks
variable {I F : Type} [Fintype I] [Field F]

/-- The kernel of a principal submatrix, with coordinates outside
the vertex set padded by zero. -/
@[expose] def kernel (M : Matrix I I F) (s : Set I) : Submodule F (I → F) where
  carrier := {x | (∀ i ∉ s, x i = 0) ∧ (∀ i ∈ s, (M *ᵥ x) i = 0)}
  zero_mem' := ⟨fun _ _ => rfl,by simp⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨fun i hi => by rw [Pi.add_apply,hx.1 _ hi,hy.1 _ hi,add_zero],
      fun i hi => by rw [mulVec_add,Pi.add_apply,hx.2 _ hi,hy.2 _ hi,add_zero]⟩
  smul_mem' := by
    intro c x hx
    exact ⟨fun i hi => by rw [Pi.smul_apply,hx.1 _ hi,smul_zero],
      fun i hi => by rw [mulVec_smul,Pi.smul_apply,hx.2 _ hi,smul_zero]⟩

theorem kernel_dim (M : Matrix I I F) (s : Set I) :
    finrank F (kernel M s) =
    nullity (M.submatrix (Subtype.val : s → I) Subtype.val) := by
  let A : Matrix s s F := M.submatrix (Subtype.val : s → I) Subtype.val
  have he (x : I → F) (hx : ∀ i ∉ s, x i = 0) (i : s) :
      (A *ᵥ (x ∘ Subtype.val)) i = (M *ᵥ x) i.val :=
    congrFun (Grid.restrict_mul M s x hx) i.val
  let f : kernel M s →ₗ[F] LinearMap.ker A.mulVecLin := {
    toFun x := ⟨x.val ∘ Subtype.val,funext fun i => (he x.val x.2.1 i).trans (x.2.2 _ i.2)⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have hi : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    funext i
    by_cases h' : i ∈ s
    · exact congrFun (congrArg Subtype.val h) ⟨i,h'⟩
    · exact (x.2.1 i h').trans (y.2.1 i h').symm
  have hu : Function.Surjective f := by
    intro y
    let x (i : I) := if h : i ∈ s then y.val ⟨i,h⟩ else 0
    have hx : ∀ i ∉ s, x i = 0 := fun i h => by simp [x,h]
    have hv : x ∘ (Subtype.val : s → I) = y.val := by ext i;simp [x]
    refine ⟨⟨x,hx,fun i hi => ?_⟩,Subtype.ext hv⟩
    rw [← he x hx ⟨i,hi⟩,hv,show A *ᵥ y.val = 0 from y.property]
    rfl
  exact (LinearEquiv.ofBijective f ⟨hi,hu⟩).finrank_eq

variable [DecidableEq I]

omit [Fintype I] in
theorem restrict_pencil (A : Matrix I I ℤ) (t : F) (s : Set I) :
    (pencil A t).submatrix (Subtype.val : s → I) Subtype.val =
      pencil (A.submatrix (Subtype.val : s → I) Subtype.val) t := by
  ext i j
  simp only [pencil,submatrix_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,
    Walks.liftM,Matrix.map_apply,Subtype.val_injective.eq_iff]

theorem kernel_pencil (A : Matrix I I ℤ) (t : F) (s : Set I) :
    finrank F (kernel (pencil A t) s) =
      left (A.submatrix (Subtype.val : s → I) Subtype.val) t ∅ := by
  rw [kernel_dim,restrict_pencil,left_empty]

theorem kernel_mem {A : Matrix I I ℤ} {t : F} {s : Set I} {x : I → F} :
    x ∈ kernel (pencil A t) s ↔ (∀ i ∉ s, x i = 0) ∧
      ∀ i ∈ s, t*x i = (Walks.liftM F A *ᵥ x) i := by
  change ((∀ i ∉ s, x i = 0) ∧ (∀ i ∈ s, (pencil A t *ᵥ x) i = 0)) ↔ _
  simp only [pencil,
    sub_mulVec,smul_mulVec,one_mulVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_eq_zero]

end Input
end ConnectedDS
