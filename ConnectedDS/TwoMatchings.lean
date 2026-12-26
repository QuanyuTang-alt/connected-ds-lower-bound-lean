module

public import ConnectedDS.Neighbour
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
variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {A B C : Set V} {r n b : ℕ}

namespace Matching
variable (h : Matching G A B C r)
include h

theorem near_A {i j : V} (hi : i ∈ A) (he : G.Adj i j) : j ∈ B := by
  by_contra hn
  exact no_neighbour (G := G) (A := A) (i := j) (by rw [h.first,vec,ite_eq_right hn]) i hi he.symm

theorem near_B {i j : V} (hi : i ∈ B) (he : G.Adj i j) : j ∈ A ∨ j ∈ C := by
  by_contra! hn
  exact no_neighbour (G := G) (A := B) (i := j) (by
    rw [h.second,Pi.add_apply,vec,vec,ite_eq_right hn.1,ite_eq_right hn.2,zero_add]) i hi he.symm

theorem from_B (i : B) : ∃ j : A, ∀ k : A, G.Adj i k ↔ k = j :=
  one_neighbour (by rw [h.first,vec,ite_eq_left i.2])

theorem to_B {i : V} (hi : i ∈ A ∨ i ∈ C) :
    ∃ j : B, ∀ k : B, G.Adj i k ↔ k = j := by
  apply one_neighbour
  rw [h.second,Pi.add_apply,vec,vec]
  rcases hi with hi|hi
  · rw [ite_eq_left hi,ite_eq_right (Set.disjoint_left.mp h.ac hi),add_zero]
  · rw [ite_eq_right (Set.disjoint_right.mp h.ac hi),ite_eq_left hi,zero_add]

theorem first_edge : ∃ f : B ≃ A, ∀ i : B, ∀ j : V, G.Adj (f i) j ↔ j = i.val := by
  choose f hf using h.from_B
  have he (i : B) (j : V) : G.Adj (f i) j ↔ j = i.val := by
    have hx := ((hf i _).mpr rfl).symm
    obtain ⟨k,hk⟩ := h.to_B (i := f i) (.inl (f i).2)
    have hi := (hk i).mp hx
    exact ⟨fun h' => congrArg Subtype.val (((hk ⟨j,h.near_A (f i).2 h'⟩).mp h').trans hi.symm),
      fun h' => h'.symm ▸ hx⟩
  have hin : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    exact (he j _).mp (by rw [← hij];exact (he i _).mpr rfl)
  have hb := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hin,h.b.trans h.a.symm⟩
  exact ⟨Equiv.ofBijective f hb,he⟩

variable [DecidableEq V]

theorem second_edge (hu : Border.Units (G.adjMatrix ℤ)) (f : B ≃ A)
    (hf : ∀ i : B, ∀ j : V, G.Adj (f i) j ↔ j = i.val) :
    ∃ g : B ≃ C, ∀ i : B, ∀ j : V, G.Adj i j ↔ j = (f i).val ∨ j = (g i).val := by
  have ha (i : B) (j : A) : G.Adj i j ↔ j = f i := by
    obtain ⟨k,rfl⟩ := f.surjective j
    rw [G.adj_comm,hf,Subtype.val_inj,eq_comm,f.injective.eq_iff]
  choose w hw using fun j : C => h.to_B (i := j) (.inr j.2)
  have hs : Function.Surjective w := by
    intro i
    obtain ⟨k,he,hn⟩ := another hu ((hf i _).mpr rfl) (fun j => (hf i j).mp)
    rcases h.near_B i.2 he with hA|hC
    · exact (hn (congrArg Subtype.val ((ha i ⟨k,hA⟩).mp he))).elim
    · exact ⟨⟨k,hC⟩,((hw ⟨k,hC⟩ i).mp he.symm).symm⟩
  let e : C ≃ B := Equiv.ofBijective w ((Fintype.bijective_iff_surjective_and_card w).mpr
    ⟨hs,h.c.trans h.b.symm⟩)
  have hc (i : B) (j : C) : G.Adj i j ↔ j = e.symm i := by
    rw [G.adj_comm,hw,e.eq_symm_apply,eq_comm]
    rfl
  refine ⟨e.symm,fun i j => ⟨fun hh => ?_,?_⟩⟩
  · rcases h.near_B i.2 hh with hj|hj
    · exact .inl (congrArg Subtype.val ((ha i ⟨j,hj⟩).mp hh))
    · exact .inr (congrArg Subtype.val ((hc i ⟨j,hj⟩).mp hh))
  · rintro (rfl|rfl)
    · exact (ha i _).mpr rfl
    · exact (hc i _).mpr rfl

end Matching

end Input
end ConnectedDS
