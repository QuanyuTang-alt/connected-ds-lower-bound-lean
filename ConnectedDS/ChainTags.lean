module

public import ConnectedDS.TwoMatchings
public import ConnectedDS.CompleteSlots
public import ConnectedDS.InputTheorem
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

structure Arranged (G : SimpleGraph V) (A B C : Set V) (e : Vertex (Fin n) r ≃ V) : Prop where
  a : ∀ v, v ∈ Set.range endpt ↔ e v ∈ A
  b : ∀ v, v ∈ Set.range mid ↔ e v ∈ B
  c : ∀ v, v ∈ Set.range ctr ↔ e v ∈ C
  tip : ∀ i v, G.Adj (e (endpt i)) (e v) ↔ v = mid i
  middle : ∀ i v, G.Adj (e (mid i)) (e v) ↔ v = endpt i ∨ v = ctr i

theorem Matching.arrange (h : Matching G A B C r) (hu : Border.Units (G.adjMatrix ℤ))
    (hv : Fintype.card V = n+3*r) :
    ∃ e : Vertex (Fin n) r ≃ V, Arranged G A B C e := by
  obtain ⟨f,hf⟩ := h.first_edge
  obtain ⟨g,hg⟩ := h.second_edge hu f hf
  let m : Fin r ≃ B := Fintype.equivOfCardEq (by rw [Fintype.card_fin,h.b])
  let a := m.trans f
  let c := m.trans g
  have hd {X Y : Set V} (hd : Disjoint X Y) (x : X) (y : Y) : x.val ≠ y.val :=
    fun he => Set.disjoint_left.mp hd x.2 (he.symm ▸ y.2)
  obtain ⟨e,he,hm,hc⟩ := complete_tags hv (fun i => (a i).val) (fun i => (m i).val)
    (fun i => (c i).val) (Subtype.val_injective.comp a.injective)
    (Subtype.val_injective.comp m.injective) (Subtype.val_injective.comp c.injective)
    (fun i j => hd h.ab _ _) (fun i j => hd h.ac _ _) (fun i j => hd h.bc _ _)
  refine ⟨e,range_slot a he,range_slot m hm,range_slot c hc,?_,?_⟩
  · intro i v
    rw [he,show a i = f (m i) from rfl,hf,← hm,e.injective.eq_iff]
  · intro i v
    rw [hm,hg,show f (m i) = a i from rfl,show g (m i) = c i from rfl,← he,← hc,
      e.injective.eq_iff,e.injective.eq_iff]

variable {I : Type} (H : SimpleGraph (Site I r)) (Z : Extra b → Set (Vertex I r))

theorem model_tip (i : Fin r) (v : Vertex I r) :
    (model H Z).graph.Adj (endpt i) v ↔ v = mid i := by
  change body H (endpt i) v = 1 ↔ _
  rcases v with (v|v)|(v|v) <;>
    simp [body,Border.grow,Border.bip,endpt,mid,Matrix.one_apply,eq_comm]

theorem model_mid (i : Fin r) (v : Vertex I r) :
    (model H Z).graph.Adj (mid i) v ↔ v = endpt i ∨ v = ctr i := by
  change body H (mid i) v = 1 ↔ _
  rcases v with (v|v)|(v|v) <;>
    simp [body,Border.grow,Border.bip,endpt,mid,ctr,Matrix.one_apply,eq_comm]

end Input
end ConnectedDS
