module

public import ConnectedDS.Accepted
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Module
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Input
open Chance Walks Krylov
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] {r l : ℕ}
  {G : SimpleGraph I} {σ τ : Toss I r} {t : F} {x : Vertex I r → F}

variable {b : ℕ} {H H' : SimpleGraph (Site I r)} {Z Z' : Extra b → Set (Vertex I r)}

omit [Fintype I] [DecidableEq I] in
theorem model_active (H : SimpleGraph (Site I r)) (Z : Extra b → Set (Vertex I r)) (i j) :
    (model H Z).graph.Adj (.inl i) (.inl j) ↔ H.Adj i j := by
  change H.adjMatrix ℤ i j = 1 ↔ _
  rw [SimpleGraph.adjMatrix_apply]
  split <;> simp_all

omit [Fintype I] [DecidableEq I] in
theorem model_unique (he : (model H Z).graph = (model H' Z').graph) : H = H' := by
  ext i j
  rw [← model_active H Z,he,model_active H' Z']

@[expose] def liftSite (e : Equiv.Perm I) (r : ℕ) : Equiv.Perm (Site I r) :=
  Equiv.sumCongr e (Equiv.refl _)

@[expose] def liftVertex (e : Equiv.Perm I) (r : ℕ) : Equiv.Perm (Vertex I r) :=
  Equiv.sumCongr (liftSite e r) (Equiv.refl _)

omit [Fintype I] [DecidableEq I] in
theorem lift_matrix (H : SimpleGraph (Site I r)) (e : Equiv.Perm I) (i j : Vertex I r) :
    body H (liftVertex e r i) (liftVertex e r j) = body (H.comap (liftSite e r)) i j := by
  rcases i with (i|i)|(i|i) <;> rcases j with (j|j)|(j|j) <;>
    simp [body,Border.grow,liftVertex,liftSite,SimpleGraph.adjMatrix]
  all_goals exact if_congr Iff.rfl rfl rfl

omit [Fintype I] [DecidableEq I] in
theorem lift_tag (e : Equiv.Perm I) (i : Fin 3) (j : Fin r) :
    liftVertex e r (tag i j) = tag i j := by
  unfold tag
  split_ifs <;> rfl

omit [Fintype I] [DecidableEq I] in
theorem model_relabel (H : SimpleGraph (Site I r)) (Z : Extra b → Set (Vertex I r))
    (e : Equiv.Perm I) : (model (H.comap (liftSite e r)) (fun i => liftVertex e r ⁻¹' Z i)).Same
      (model H Z) := by
  let f : (model (H.comap (liftSite e r)) (fun i => liftVertex e r ⁻¹' Z i)).graph ≃g
      (model H Z).graph := {
    toEquiv := liftVertex e r
    map_rel_iff' := by
      intro i j
      exact iff_of_eq (congrArg (· = 1) (lift_matrix H e i j)) }
  refine ⟨f,?_⟩
  rintro (i|i) v
  · change v ∈ Set.range (tag i) ↔ liftVertex e r v ∈ Set.range (tag i)
    exact ⟨fun ⟨j,h⟩ => ⟨j,(lift_tag e i j).symm.trans (congrArg _ h)⟩,
      fun ⟨j,h⟩ => ⟨j,(liftVertex e r).injective ((lift_tag e i j).trans h)⟩⟩
  · rfl

theorem model_core (H : SimpleGraph (Site I r)) (Z : Extra b → Set (Vertex I r))
    {G : SimpleGraph I} (e : G ≃g H.comap Sum.inl) :
    ∃ B : Bundle I r, ∃ Z', (model (assemble G B) Z').Same (model H Z) := by
  obtain ⟨⟨G',B⟩,he⟩ := (compose I r).surjective (H.comap (liftSite e.toEquiv r))
  change assemble G' B = _ at he
  have hg : G' = G := by
    rw [← assemble_left G' B,he]
    ext i j
    exact e.map_rel_iff
  subst G'
  refine ⟨B,(fun i => liftVertex e.toEquiv r ⁻¹' Z i),?_⟩
  rw [he]
  exact model_relabel H Z e.toEquiv

end Input
end ConnectedDS
