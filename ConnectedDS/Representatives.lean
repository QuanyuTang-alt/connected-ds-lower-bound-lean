module

public import ConnectedDS.Marked
public import ConnectedDS.Motion
public import ConnectedDS.FiberCount
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Finset Equiv
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Orbit
variable {I : Type} [Fintype I] [DecidableEq I] {n r L w : ℕ}

theorem representatives {D : Type} (s : Finset D) (R : Setoid D) :
    ∃ t : Finset D, t ⊆ s ∧ (∀ a ∈ s, ∃ b ∈ t, R.r b a) ∧
      ∀ a ∈ t, ∀ b ∈ t, R.r a b → a = b := by
  let f := Quotient.mk R
  let A := s.image f
  have h (i : A) := mem_image.mp i.2
  choose g hg hf using h
  refine ⟨A.attach.image g,?_,?_,?_⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact hg i
  · intro a ha
    let i : A := ⟨f a,mem_image_of_mem f ha⟩
    exact ⟨g i,mem_image_of_mem g (mem_attach A i),Quotient.exact (hf i)⟩
  · intro a ha b hb hab
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    have he : f (g i) = f (g j) := Quotient.sound hab
    rw [hf,hf] at he
    exact congrArg g (Subtype.ext he)

@[expose] def iso (I : Type) : Setoid (SimpleGraph I) where
  r G H := Nonempty (G ≃g H)
  iseqv := ⟨fun _ => ⟨.refl⟩,fun ⟨e⟩ => ⟨e.symm⟩,fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

theorem perm_bound (hi : Fintype.card I ≤ 2^L) :
    Fintype.card (Perm I) ≤ 2^(L*Fintype.card I) := by
  rw [pow_mul]
  have h : Function.Injective (fun e : Perm I => (e : I → I)) :=
    fun _ _ h => Equiv.ext (congrFun h)
  apply (Fintype.card_le_of_injective _ h).trans
  rw [Fintype.card_fun]
  exact Nat.pow_le_pow_left hi _

theorem count_reps {K : Type} (s : Finset (Marked I K))
    (h : ∀ P ∈ s, ∀ Q ∈ s, P.graph = Q.graph → P = Q) :
    ∃ B ⊆ s, Marked.Irredundant B ∧ s.card ≤ B.card * Fintype.card (Perm I) := by
  obtain ⟨B,hb,hr,hh⟩ := representatives s (Marked.classes I K)
  refine ⟨B,hb,hh,?_⟩
  have hc : s.image Marked.graph ⊆
      (B ×ˢ (univ : Finset (Perm I))).image (fun z => z.1.graph.map z.2) := by
    intro G hG
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hG
    obtain ⟨Q,hQ,e,_⟩ := hr P hP
    refine mem_image.mpr ⟨(Q,e.toEquiv),mem_product.mpr ⟨hQ,mem_univ _⟩,?_⟩
    change Q.graph.map e.toEquiv.toEmbedding = P.graph
    rw [← SimpleGraph.comap_symm]
    ext i j
    exact e.symm.map_rel_iff
  have ht := (card_le_card hc).trans card_image_le
  rw [card_image_iff.mpr (show Set.InjOn Marked.graph (s : Set (Marked I K)) from
    fun a ha b hb he => h a ha b hb he),card_product,card_univ] at ht
  exact ht

end Orbit
end ConnectedDS
