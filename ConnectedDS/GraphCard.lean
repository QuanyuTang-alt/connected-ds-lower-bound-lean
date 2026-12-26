module

public import ConnectedDS.Definitions
public import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

variable (I : Type) [Fintype I] [DecidableEq I]

/-- A labelled graph makes one free binary choice per unordered pair. -/
theorem graph_card : Fintype.card (SimpleGraph I) = 2 ^ (Fintype.card I).choose 2 := by
  let E := (Sym2.diagSetᶜ : Set (Sym2 I))
  let f : SimpleGraph I → Set ↥E := fun G => Subtype.val ⁻¹' G.edgeSet
  let g : Set ↥E → SimpleGraph I := fun S => fromEdgeSet (Subtype.val '' S)
  have h (G : SimpleGraph I) : g (f G) = G := by
    dsimp only [g,f]
    rw [Set.image_preimage_eq_inter_range,Subtype.range_coe,
      Set.inter_eq_self_of_subset_left G.edgeSet_subset_compl_diagSet,fromEdgeSet_edgeSet]
  have h' (S : Set ↥E) : f (g S) = S := by
    ext e
    simp only [f,g,Set.mem_preimage,edgeSet_fromEdgeSet,Set.mem_sdiff]
    exact ⟨fun ⟨⟨x,hx,he⟩,_⟩ => Subtype.val_injective he ▸ hx, fun he => ⟨⟨e,he,rfl⟩,e.2⟩⟩
  exact (Fintype.card_congr (⟨f,g,h,h'⟩ : SimpleGraph I ≃ Set ↥E)).trans
    (by rw [Fintype.card_set]; unfold E; rw [Sym2.card_diagSet_compl])

theorem choose_two_add (m n : ℕ) :
    (m+n).choose 2 = m.choose 2 + n.choose 2 + m*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.choose_succ_succ, Nat.choose_succ_succ n, ih,
      Nat.choose_one_right,Nat.choose_one_right]
    ring

end ConnectedDS
