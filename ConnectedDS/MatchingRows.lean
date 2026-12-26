module

public import ConnectedDS.ChainTags
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Input
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {A B C : Set V} {r n b : ℕ}

theorem mult_range {a : Fin r → V} (ha : Function.Injective a) (G : SimpleGraph V) (i : V) :
    (G.adjMatrix ℤ *ᵥ vec (Set.range a)) i = ∑ j, G.adjMatrix ℤ i (a j) := by
  rw [mulVec,dotProduct]
  let S := univ.image a
  rw [← sum_subset (subset_univ S)]
  · exact sum_image (f := fun j => G.adjMatrix ℤ i j * vec (Set.range a) j) ha.injOn
      |>.trans (sum_congr rfl (fun j _ => by
        rw [vec,ite_eq_left (Set.mem_range_self j),mul_one]))
  · intro j _ hj
    have he : j ∉ Set.range a := by
      rintro ⟨k,rfl⟩
      exact hj (mem_image_of_mem _ (mem_univ k))
    rw [vec,ite_eq_right he,mul_zero]

omit [Fintype V] in
theorem vec_range {a : Fin r → V} (ha : Function.Injective a) (i : V) :
    vec (Set.range a) i = ∑ j, if i = a j then (1:ℤ) else 0 := by
  by_cases hi : i ∈ Set.range a
  · obtain ⟨j,rfl⟩ := hi
    rw [vec,ite_eq_left (Set.mem_range_self j),sum_eq_single_of_mem j (mem_univ _)]
    · simp
    · exact fun k _ h => ite_eq_right (fun he => h (ha he.symm))
  · rw [vec,ite_eq_right hi]
    exact (sum_eq_zero (fun j _ => ite_eq_right (fun he => hi ⟨j,he.symm⟩))).symm

variable {I : Type} [Fintype I] [DecidableEq I]
  (H : SimpleGraph (Site I r)) (Z : Extra b → Set (Vertex I r))

omit [Fintype I] [DecidableEq I] in
theorem ctr_inj : Function.Injective (ctr : Fin r → Vertex I r) :=
  Sum.inl_injective.comp Sum.inr_injective

omit [Fintype I] [DecidableEq I] in
theorem mid_inj : Function.Injective (mid : Fin r → Vertex I r) :=
  Sum.inr_injective.comp Sum.inl_injective

omit [Fintype I] [DecidableEq I] in
theorem endpt_inj : Function.Injective (endpt : Fin r → Vertex I r) :=
  Sum.inr_injective.comp Sum.inr_injective

theorem model_first : (model H Z).graph.adjMatrix ℤ *ᵥ vec (Set.range endpt) =
    vec (Set.range mid) := by
  funext i
  rw [mult_range endpt_inj,vec_range mid_inj]
  apply sum_congr rfl
  intro j _
  rw [SimpleGraph.adjMatrix_apply,(model H Z).graph.adj_comm,model_tip]
  by_cases h : i = mid j <;> simp [h]

theorem model_second : (model H Z).graph.adjMatrix ℤ *ᵥ vec (Set.range mid) =
    vec (Set.range endpt) + vec (Set.range ctr) := by
  funext i
  rw [mult_range mid_inj,Pi.add_apply,vec_range endpt_inj,vec_range ctr_inj,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [SimpleGraph.adjMatrix_apply,(model H Z).graph.adj_comm,model_mid]
  by_cases h : i = endpt j
  · subst i;simp [endpt,ctr]
  · simp [h]

theorem model_matching : Matching (model H Z).graph
    (Set.range endpt) (Set.range mid) (Set.range ctr) r := by
  have he (A : Set (Vertex I r)) (e : Fin r ≃ A) : Fintype.card A = r :=
    (Fintype.card_congr e.symm).trans (Fintype.card_fin _)
  refine ⟨?_,?_,?_,he _ (Equiv.ofInjective _ endpt_inj),he _ (Equiv.ofInjective _ mid_inj),
    he _ (Equiv.ofInjective _ ctr_inj),model_first H Z,model_second H Z⟩
  all_goals
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ⟨j,h⟩
    simp [endpt,mid,ctr] at h

end Input
end ConnectedDS
