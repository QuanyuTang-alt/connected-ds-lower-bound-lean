module

public import ConnectedDS.Selection
public import ConnectedDS.Reduction
import Mathlib.Tactic.Linarith

public section
open Real Filter
open scoped Classical
namespace ConnectedDS

/-- For fixed comparison data, extract one attachment and at least half of
the generating classes. The evaluation may depend on the chosen attachment.
The larger family in this estimate is the family of coefficient lists. -/
theorem extract_half {α β γ Ω : Type} (B : Finset α) (L : Finset β)
    (code : α → β) (evaluate : Ω → β → γ)
    (inside : ∀ i ∈ B, code i ∈ L) (inj : Set.InjOn code B)
    (outcomes : Finset Ω) (hne : outcomes.Nonempty)
    (total : Ω → ℕ) (upper : ℝ)
    (dominates : ∀ w ∈ outcomes, L.card - (L.image (evaluate w)).card ≤ total w)
    (mean : ∑ w ∈ outcomes, (total w : ℝ) ≤ outcomes.card * upper)
    (small : 4 * upper ≤ B.card) :
    ∃ w ∈ outcomes, ∃ S : Finset α, S ⊆ B ∧ B.card ≤ 2 * S.card ∧
      ∀ i ∈ S, ∀ b ∈ L, evaluate w b = evaluate w (code i) → b = code i := by
  obtain ⟨w, hw, h⟩ := choose_outcome outcomes hne _ total upper dominates mean
  refine ⟨w, hw, select_unique B L code (evaluate w) inside inj ?_⟩
  have hc : 4 * ((L.card - (L.image (evaluate w)).card : ℕ) : ℝ) ≤ B.card := by
    linarith
  exact_mod_cast hc

/-- Turn labelled representatives of a finite set into the indexed family
used in the last step. Distinct representatives must have different spectra. -/
theorem index_survivors {α : Type} {N : ℕ} (S : Finset α)
    (G : α → SimpleGraph (Fin N))
    (hc : ∀ i ∈ S, (G i).Connected) (hd : ∀ i ∈ S, IsDS (G i))
    (sep : ∀ i ∈ S, ∀ j ∈ S, adjPoly (G i) = adjPoly (G j) → i = j) :
    ∃ F : Fin S.card → SimpleGraph (Fin N),
      (∀ i, (F i).Connected) ∧ (∀ i, IsDS (F i)) ∧
      Function.Injective (fun i => adjPoly (F i)) := by
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨fun i => G (e i).val, fun i => hc _ (e i).property, fun i => hd _ (e i).property, ?_⟩
  intro i j he
  exact e.injective (Subtype.ext (sep _ (e i).property _ (e j).property he))

/-- If a spectral competitor determines an evaluated coefficient list,
uniqueness of that evaluation suffices. The arbitrary competitor is allowed
to be disconnected. -/
theorem ds_of_reconstruction {β γ : Type} {N : ℕ}
    (G : SimpleGraph (Fin N)) (L : Finset β) (evaluate : β → γ) (b : β)
    (unique : ∀ b' ∈ L, evaluate b' = evaluate b → b' = b)
    (readback : ∀ H : SimpleGraph (Fin N), adjPoly H = adjPoly G →
      ∃ b' ∈ L, evaluate b' = evaluate b ∧ (b' = b → Nonempty (G ≃g H))) :
    IsDS G := by
  intro H hH
  obtain ⟨b', hb', he, h⟩ := readback H hH
  exact h (unique b' hb' he)

end ConnectedDS
