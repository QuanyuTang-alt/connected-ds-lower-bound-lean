module

public import ConnectedDS.FirstJets
public import ConnectedDS.MatchingRows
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

variable {W : Type} [Fintype W] {P : Marked V (Tags b)} {Q : Marked W (Tags b)}
  {D : ℝ} {S T : Finset (Exterior n r b)}

theorem Valid.triple {P : Exterior n r b} (h : Valid P D) : Triple P r := by
  obtain ⟨_,H,Z,rfl,_⟩ := h
  exact model_matching H Z

omit [DecidableEq V] in
theorem Triple.transfer (ht : Triple P r) (h : EqualMoments P Q 2) : Triple Q r := by
  refine ⟨h.disjoint ht.ab,h.disjoint ht.ac,h.disjoint ht.bc,
    (h.card _).symm.trans ht.a,(h.card _).symm.trans ht.b,(h.card _).symm.trans ht.c,?_,?_⟩
  · exact h.image (i := .inl 0) (j := .inl 1) ht.first
  · exact h.add (i := .inl 1) (j := .inl 0) (k := .inl 2) ht.second

theorem Families.recover {Q : Marked V (Tags b)}
    (h : Families n r b D S T) {P : Exterior n r b} (hp : P ∈ T)
    (hm : EqualMoments P Q 2) (hu : Border.Units (Q.graph.adjMatrix ℤ))
    (hv : Fintype.card V = n+3*r) :
    ∃ P' ∈ S, P'.Same Q :=
  h.cover.from_triple ((h.valid P hp).triple.transfer hm) hu hv

end Input
end ConnectedDS
