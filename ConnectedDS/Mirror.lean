module

public import ConnectedDS.CellRigidity
import Mathlib.Tactic.FieldSimp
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

variable {V W K : Type} [Fintype V] [Fintype W]

@[expose] def Mirror (V : Type) [Fintype V] (W : Type) [Fintype W] :=
  {u : (V → ℝ) →ₗ[ℝ] (W → ℝ) // ∀ x y, u x ⬝ᵥ u y = x ⬝ᵥ y}

namespace Mirror
@[expose] def apply (u : Mirror V W) := u.val
theorem dot (u : Mirror V W) (x y : V → ℝ) : u.apply x ⬝ᵥ u.apply y = x ⬝ᵥ y := u.property x y

@[expose] def comp {Z : Type} [Fintype Z] (v : Mirror W Z) (u : Mirror V W) : Mirror V Z :=
  ⟨v.apply.comp u.apply,fun x y => (v.dot _ _).trans (u.dot x y)⟩

@[expose] def initial (e : W ≃ V) : Mirror V W :=
  ⟨⟨⟨fun x => x ∘ e,fun _ _ => rfl⟩, fun _ _ => rfl⟩,
    fun x y => Equiv.sum_comp e (fun i => x i * y i)⟩

@[expose] def flip (a : V → ℝ) : Mirror V V := by
  let c : ℝ := 2 / (a ⬝ᵥ a)
  let L : (V → ℝ) →ₗ[ℝ] (V → ℝ) := {
    toFun := fun x => x - (c * (a ⬝ᵥ x)) • a
    map_add' := fun x y => by rw [dotProduct_add,mul_add,add_smul,add_sub_add_comm]
    map_smul' := fun t x => by simp [dotProduct_smul,smul_sub,mul_smul,mul_left_comm c t]
  }
  refine ⟨L,fun x y => ?_⟩
  change (x - (c * (a ⬝ᵥ x)) • a) ⬝ᵥ (y - (c * (a ⬝ᵥ y)) • a) = _
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,dotProduct_comm x a]
  by_cases h : a ⬝ᵥ a = 0
  · simp [c,h]
  · unfold c
    field_simp
    ring

theorem flip_apply (a x : V → ℝ) :
    (flip a).apply x = x - (2 / (a ⬝ᵥ a) * (a ⬝ᵥ x)) • a := rfl

theorem flip_fix (a x : V → ℝ) (h : a ⬝ᵥ x = 0) : (flip a).apply x = x := by
  simp [flip_apply,h]

theorem flip_swap (x y : V → ℝ) (h : x ⬝ᵥ x = y ⬝ᵥ y) : (flip (x-y)).apply x = y := by
  rw [flip_apply]
  by_cases hh : x - y = 0
  · simp [sub_eq_zero.mp hh]
  have hd := mt dotProduct_self_eq_zero.mp hh
  have hh' : 2 / ((x-y) ⬝ᵥ (x-y)) * ((x-y) ⬝ᵥ x) = 1 := by
    field_simp
    simp only [sub_dotProduct,dotProduct_sub,dotProduct_comm y x,h]
    ring
  rw [hh',one_smul,sub_sub_cancel]

theorem align (hc : Fintype.card V = Fintype.card W) {x : K → V → ℝ} {y : K → W → ℝ}
    (h : ∀ i j, x i ⬝ᵥ x j = y i ⬝ᵥ y j) (s : Finset K) :
    ∃ u : Mirror V W, ∀ i ∈ s, u.apply (x i) = y i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨initial (Fintype.equivOfCardEq hc.symm),by simp⟩
  | @insert i s _ ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨(flip (u.apply (x i) - y i)).comp u,fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl|hj
    · exact flip_swap _ _ ((u.dot _ _).trans (h _ _))
    · change (flip _).apply (u.apply (x j)) = _
      rw [flip_fix,hu _ hj]
      rw [sub_dotProduct,u.dot,hu _ hj,h,sub_self]

theorem exists_of_gram [Fintype K] (hc : Fintype.card V = Fintype.card W)
    {x : K → V → ℝ} {y : K → W → ℝ}
    (h : ∀ i j, x i ⬝ᵥ x j = y i ⬝ᵥ y j) :
    ∃ u : Mirror V W, ∀ i, u.apply (x i) = y i := by
  simpa using align hc h univ

end Mirror

end Cells
end ConnectedDS
