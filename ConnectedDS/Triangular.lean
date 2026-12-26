module

public import ConnectedDS.Tangent
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

public section
open Matrix Module
noncomputable section
namespace ConnectedDS
variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {C S : Finset V} {x : V} {d : ℕ}

/-- The evaluations at x of all admissible polynomial rows form a
subspace of the dual. -/
@[expose] def rowSpace (C : Finset V) (d : ℕ) (x : V) : Submodule ℚ (Dual ℚ V) where
  carrier := {l | ∃ B, RelationRow C d x B ∧ B x = l}
  zero_mem' := ⟨fun _ => 0, ⟨fun _ => Low.const _ 0, fun _ _ => rfl⟩, rfl⟩
  add_mem' := by
    rintro f g ⟨B, ⟨hb, he⟩, rfl⟩ ⟨D, ⟨hd, hq⟩, rfl⟩
    exact ⟨fun y => B y + D y, ⟨fun v => (hb v).add (hd v),
      fun y hy => by simp [he _ hy, hq _ hy]⟩, rfl⟩
  smul_mem' := by
    rintro r _ ⟨B, ⟨hb, he⟩, rfl⟩
    exact ⟨fun y => r • B y, ⟨fun v => (hb v).const_mul r,
      fun y hy => by simp [he _ hy]⟩, rfl⟩

theorem rowSpace_annihilator (C : Finset V) (d : ℕ) (x : V) :
    (rowSpace C d x).dualCoannihilator = tangent C d x := by
  ext v
  rw [Submodule.mem_dualCoannihilator]
  constructor
  · exact fun h B hb => h (B x) ⟨B, hb, rfl⟩
  · rintro h _ ⟨B, hb, rfl⟩
    exact h B hb

theorem tangent_restrict {U : Submodule ℚ V}
    (hc : C ⊆ S) (hU : ∀ y ∈ C, y - x ∈ U) :
    tangent C d x ≤ tangent S d x ⊓ U := by
  intro v hv
  constructor
  · intro B hB
    exact hv B ⟨hB.1, fun y hy => hB.2 y (hc hy)⟩
  · apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U v).mp
    intro φ hφ
    rw [Submodule.mem_dualAnnihilator] at hφ
    exact hv (fun _ => φ) ⟨fun _ => Low.const _ _,
      fun y hy => hφ _ (hU y hy)⟩

variable [FiniteDimensional ℚ V]

/-- At a point with trivial tangent space, the evaluated rows can be
prescribed arbitrarily. -/
theorem realize_row (h : tangent C d x = ⊥) (l : Dual ℚ V) :
    ∃ B, RelationRow C d x B ∧ B x = l := by
  have he : rowSpace C d x = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := rowSpace C d x), rowSpace_annihilator,
      h, Submodule.dualAnnihilator_bot]
  exact show l ∈ rowSpace C d x from he.symm ▸ Submodule.mem_top

/-- A low-degree polynomial equal to one at x and zero at all the other
points of C. The full ambient basis also covers zero-dimensional slices. -/
theorem tangent_separator (h : tangent C d x = ⊥) :
    ∃ f, Low (finrank ℚ V * d) f ∧ f x = 1 ∧ ∀ y ∈ C, y ≠ x → f y = 0 := by
  classical
  let b := Module.finBasis ℚ V
  choose B hB hrow using fun i => realize_row h (b.coord i)
  let A := fun y => Matrix.of fun i j => B i y (b j)
  have ht : A x = 1 := by
    ext i j
    simp [A, hrow, Module.Basis.coord_apply, Matrix.one_apply, Finsupp.single_apply]
  have hd : Low (finrank ℚ V * d) (fun y => (A y).det) := by
    have he : ∀ i j, Low d (fun y => A y i j) := fun i j => (hB i).1 (b j)
    simpa using Low.det he
  refine ⟨_, hd, by rw [ht, det_one], ?_⟩
  intro y hy hne
  have hz : A y *ᵥ b.equivFun (y - x) = 0 := by
    ext i
    have he := congrArg (B i y) (b.sum_equivFun (y - x))
    rw [(hB i).2 y hy] at he
    simpa [Matrix.mulVec, dotProduct, A, map_sum, mul_comm] using he
  by_contra hn
  have hv := congrArg (fun w => (A y)⁻¹ *ᵥ w) hz
  simp only [mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),
    one_mulVec, mulVec_zero] at hv
  exact hne (sub_eq_zero.mp (b.equivFun.injective (hv.trans (map_zero _).symm)))

end ConnectedDS
