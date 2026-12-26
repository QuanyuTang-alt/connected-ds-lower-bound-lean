module

public import ConnectedDS.ModelIso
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

omit [DecidableEq V] in
theorem extend_slot {I J : Type} [Fintype I] [Fintype J] (f : J → V)
    (hi : Function.Injective f) (hc : Fintype.card V = Fintype.card I + Fintype.card J) :
    ∃ e : (I ⊕ J) ≃ V, ∀ j, e (.inr j) = f j := by
  let L := {v // v ∉ Set.range f}
  let g : J ⊕ L ≃ V := (Equiv.sumCongr (Equiv.ofInjective f hi) (Equiv.refl L)).trans
    (Equiv.sumCompl (· ∈ Set.range f))
  have h' := Fintype.card_congr g
  rw [Fintype.card_sum] at h'
  let p : I ≃ L := Fintype.equivOfCardEq (by omega)
  exact ⟨(Equiv.sumCongr p (Equiv.refl J)).trans ((Equiv.sumComm L J).trans g),fun j => rfl⟩

omit [DecidableEq V] in
theorem complete_tags (h : Fintype.card V = n+3*r) (a b c : Fin r → V)
    (ha : Function.Injective a) (hb : Function.Injective b) (hc : Function.Injective c)
    (hab : ∀ i j, a i ≠ b j) (hac : ∀ i j, a i ≠ c j) (hbc : ∀ i j, b i ≠ c j) :
    ∃ e : Vertex (Fin n) r ≃ V, (∀ i, e (endpt i) = a i) ∧
      (∀ i, e (mid i) = b i) ∧ ∀ i, e (ctr i) = c i := by
  let f := Sum.elim c (Sum.elim b a)
  have hi : Function.Injective f := by
    apply hc.sumElim (hb.sumElim ha (fun i j => (hab j i).symm))
    rintro i (j|j)
    · exact (hbc j i).symm
    · exact (hac j i).symm
  obtain ⟨g,hg⟩ := extend_slot (I := Fin n) f hi
    (by simp only [Fintype.card_sum,Fintype.card_fin];omega)
  exact ⟨(Equiv.sumAssoc _ _ _).trans g,fun i => hg (.inr (.inr i)),
    fun i => hg (.inr (.inl i)),fun i => hg (.inl i)⟩

omit [Fintype V] [DecidableEq V] in
theorem range_slot {I : Type} {s : Fin r → I} {e : I ≃ V} {A : Set V}
    (f : Fin r ≃ A) (he : ∀ j, e (s j) = (f j).val) (i : I) :
    i ∈ Set.range s ↔ e i ∈ A := by
  constructor
  · rintro ⟨j,rfl⟩;rw [he];exact (f j).2
  · intro h
    obtain ⟨j,hj⟩ := f.surjective ⟨e i,h⟩
    exact ⟨j,e.injective ((he j).trans (congrArg Subtype.val hj))⟩

end Input
end ConnectedDS
