module

public import ConnectedDS.Frames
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

namespace Pads
variable {X I K J W W' : Type}
variable {P : Marked (X ⊕ I) (K ⊕ J)} {Q : Marked W (Key K J)} {e : Space X I ≃ W}
  [Fintype X] [Fintype I] [Fintype W]

open Input

omit [Fintype X] [Fintype W] in
theorem Frame.pin_val (h : Frame P Q e) (i : Fin 3) (v : Space X I) :
    vec (Q.sets (pin i)) (e v) = ∑ j : I, if v = level i j then (1:ℤ) else 0 := by
  let g := (Fintype.equivFin I).symm
  have hg := e.injective.comp ((level_inj (X := X) i).comp g.injective)
  have he : Q.sets (pin i) = Set.range (e ∘ level i ∘ g) := by
    ext w;rw [h.level_mem]
    simp [← Function.comp_assoc,Set.range_comp,g.surjective.range_eq,← e.eq_symm_apply]
  rw [he,vec_range hg,← Equiv.sum_comp g (fun j => if v = level i j then (1:ℤ) else 0)]
  simp

omit [Fintype X] in
theorem Frame.pin_next (h : Frame P Q e) (i : Fin 3) (v : Space X I) :
    (Q.graph.adjMatrix ℤ *ᵥ vec (Q.sets (pin i))) (e v) =
      ∑ j : I, Q.graph.adjMatrix ℤ (e (level i j)) (e v) := by
  let g := (Fintype.equivFin I).symm
  have hg := e.injective.comp ((level_inj (X := X) i).comp g.injective)
  have he : Q.sets (pin i) = Set.range (e ∘ level i ∘ g) := by
    ext w;rw [h.level_mem]
    simp [← Function.comp_assoc,Set.range_comp,g.surjective.range_eq,← e.eq_symm_apply]
  rw [he,mult_range hg,← Equiv.sum_comp g (fun j => Q.graph.adjMatrix ℤ (e (level i j)) (e v))]
  simp [SimpleGraph.adjMatrix_apply,Q.graph.adj_comm]

omit [Fintype X] in
theorem Frame.matching (h : Frame P Q e) :
    Matching Q.graph (Q.sets (pin 0)) (Q.sets (pin 1)) (Q.sets (pin 2)) (Fintype.card I) := by
  have hc (i : Fin 3) : Fintype.card (Q.sets (pin i)) = Fintype.card I := by
    have he : Q.sets (pin i) = Set.range (e ∘ level i) := Set.ext (h.level_mem _)
    exact Fintype.card_congr ((Equiv.cast (congrArg (fun s : Set W => ↥s) he)).trans
      (Equiv.ofInjective _ (e.injective.comp (level_inj i))).symm)
  refine ⟨?_,?_,?_,hc _,hc _,hc _,?_,?_⟩
  · apply Set.disjoint_left.mpr
    intro w hw hv
    obtain ⟨i,hi⟩ := (h.level_mem _ _).mp hw
    obtain ⟨j,hj⟩ := (h.level_mem _ _).mp hv
    have hh := e.injective (hi.trans hj.symm)
    simp [level,mid,tip] at hh
  · apply Set.disjoint_left.mpr
    intro w hw hv
    obtain ⟨i,hi⟩ := (h.level_mem _ _).mp hw
    obtain ⟨j,hj⟩ := (h.level_mem _ _).mp hv
    have hh := e.injective (hi.trans hj.symm)
    simp [level,tip,root] at hh
  · apply Set.disjoint_left.mpr
    intro w hw hv
    obtain ⟨i,hi⟩ := (h.level_mem _ _).mp hw
    obtain ⟨j,hj⟩ := (h.level_mem _ _).mp hv
    have hh := e.injective (hi.trans hj.symm)
    simp [level,mid,root] at hh
  · funext w;obtain ⟨v,rfl⟩ := e.surjective w
    rw [h.pin_next,h.pin_val]
    simp [level,SimpleGraph.adjMatrix_apply,h.tipEdge]
  · funext w;obtain ⟨v,rfl⟩ := e.surjective w
    rw [h.pin_next,Pi.add_apply,h.pin_val,h.pin_val,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    simp [level,SimpleGraph.adjMatrix_apply,h.midEdge]
    by_cases hv : v = tip j <;> simp [hv,tip,root]

end Pads

end Cells
end ConnectedDS
