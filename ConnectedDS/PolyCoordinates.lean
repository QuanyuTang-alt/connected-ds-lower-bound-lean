module

public import ConnectedDS.ProjectionAverage
public import ConnectedDS.Height
public import Mathlib.RingTheory.Polynomial.Basic

public section
open Polynomial Module
open scoped Classical
noncomputable section
namespace ConnectedDS
variable {I V α β : Type} [AddCommGroup V] [Module ℚ V]

/-- A finite vector of rational coefficients gives a polynomial of
the specified degree. -/
@[expose] def assemble (d : ℕ) : (Fin (d+1) → ℚ) →ₗ[ℚ] ℚ[X] :=
  (degreeLT ℚ (d+1)).subtype.comp (degreeLTEquiv ℚ (d+1)).symm.toLinearMap

theorem assemble_degree {d : ℕ} (x : Fin (d+1) → ℚ) : (assemble d x).natDegree ≤ d := by
  have h : assemble d x ∈ degreeLT ℚ (d+1) :=
    ((degreeLTEquiv ℚ (d+1)).symm x).property
  by_cases hx : assemble d x = 0
  · simp [hx]
  exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hx).mpr (mem_degreeLT.mp h))

theorem assemble_coeff {d : ℕ} (x : Fin (d+1) → ℚ) (i : Fin (d+1)) :
    (assemble d x).coeff i.val = x i :=
  congrFun ((degreeLTEquiv ℚ (d+1)).apply_symm_apply x) i

theorem assemble_of_coeff {f : ℚ[X]} {d : ℕ} (h : f.natDegree ≤ d) :
    assemble d (fun i => f.coeff i.val) = f := by
  have he : f ∈ degreeLT ℚ (d+1) := by
    rw [mem_degreeLT]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le h))
  exact congrArg Subtype.val ((degreeLTEquiv ℚ (d+1)).symm_apply_apply ⟨f,he⟩)

/-- The lists f and g on which one substitution acts. -/
abbrev PairSpace (I : Type) (d : ℕ) := (I ⊕ I) → Fin (d+1) → ℚ

theorem finrank_pairSpace [Fintype I] (d : ℕ) :
    finrank ℚ (PairSpace I d) = (Fintype.card I + Fintype.card I) * (d + 1) := by
  simp [PairSpace, finrank_pi_fintype]

namespace PairSpace
variable {d : ℕ}

@[expose] def coord (i : I ⊕ I) : PairSpace I d →ₗ[ℚ] ℚ[X] where
  toFun x := assemble d (x i)
  map_add' := fun x y => map_add (assemble d) (x i) (y i)
  map_smul' := fun r x => map_smul (assemble d) r (x i)

@[expose] def polys (d : ℕ) : PairSpace I d →ₗ[ℚ] (I ⊕ I → ℚ[X]) :=
  LinearMap.pi coord

theorem polys_apply (x : PairSpace I d) (i : I ⊕ I) :
    polys d x i = assemble d (x i) := rfl

theorem polys_injective : Function.Injective (polys (I := I) d) := by
  intro x y he
  funext i j
  rw [← assemble_coeff (x i) j, ← assemble_coeff (y i) j]
  exact congrArg (fun q : ℚ[X] => q.coeff j.val) (congrFun he i)

@[expose] def pack (d : ℕ) (x : I → ℤ[X] × ℤ[X]) : PairSpace I d :=
  fun i n => (ratPoly (Sum.elim (fun k => (x k).1) (fun k => (x k).2) i)).coeff n.val

theorem polys_pack {x : I → ℤ[X] × ℤ[X]} {h : ℝ}
    (hx : ∀ i, Fits (x i).1 d h ∧ Fits (x i).2 d h) (i : I ⊕ I) :
    polys d (pack d x) i =
      ratPoly (Sum.elim (fun k => (x k).1) (fun k => (x k).2) i) := by
  rw [polys_apply]
  unfold pack
  apply assemble_of_coeff
  rw [ratPoly_degree]
  cases i with
  | inl j => exact (hx j).1.deg
  | inr j => exact (hx j).2.deg

theorem pack_injOn (s : Finset (I → ℤ[X] × ℤ[X])) {h : ℝ}
    (hs : ∀ x ∈ s, ∀ i, Fits (x i).1 d h ∧ Fits (x i).2 d h) :
    Set.InjOn (pack (I := I) d) ↑s := by
  intro x hx y hy he
  have hp (i : I ⊕ I) := (polys_pack (hs x hx) i).symm.trans
    ((congrFun (congrArg (polys d) he) i).trans (polys_pack (hs y hy) i))
  funext i
  exact Prod.ext (ratPoly_injective (hp (.inl i))) (ratPoly_injective (hp (.inr i)))

end PairSpace
end ConnectedDS
