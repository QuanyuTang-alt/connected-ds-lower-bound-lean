module

public import ConnectedDS.Counting
public import ConnectedDS.JoinOrder
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

public section
open scoped Classical

namespace ConnectedDS

/-- Mathlib indexes the eigenvalues with multiplicities in a common order.
Thus the integer characteristic polynomial tests precisely cospectrality. -/
theorem adjPoly_eq_iff_eigenvalues_eq {N : ℕ} (G H : SimpleGraph (Fin N)) :
    adjPoly G = adjPoly H ↔
      (hermitian_graph G).eigenvalues = (hermitian_graph H).eigenvalues := by
  change spectrum G = spectrum H ↔ _
  rw [(hermitian_graph G).eigenvalues_eq_eigenvalues_iff (hermitian_graph H),
    char_realAdj, char_realAdj, overR_injective.eq_iff]

/-- The fixed vertex type in `IsDS` loses no competitors. Equality of the
two characteristic polynomials first forces equal numbers of vertices. -/
theorem isDS_iff_all_finite {N : ℕ} (G : SimpleGraph (Fin N)) :
    IsDS G ↔ ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V),
      spectrum H = adjPoly G → Nonempty (G ≃g H) := by
  constructor
  · intro h V _ _ H he
    have hn : Fintype.card V = Fintype.card (Fin N) := by
      simpa only [spectrum, adjPoly, Matrix.charpoly_natDegree_eq_dim] using
        congrArg Polynomial.natDegree he
    let e := Fintype.equivOfCardEq hn
    obtain ⟨f⟩ := h (H.map e) ((adjPoly_map e H).trans he)
    exact ⟨f.trans (SimpleGraph.Iso.map e H).symm⟩
  intro h H he
  exact h (Fin N) H he

/-- Equivalently, the count is the number of different characteristic
polynomials attained by all DS graphs. The map to spectra is injective
on the quotient precisely because its representatives are DS. -/
theorem count_eq_spectra (N : ℕ) :
    count N = Nat.card {p : Polynomial ℤ // ∃ G : SimpleGraph (Fin N),
      IsDS G ∧ adjPoly G = p} := by
  let S := {p : Polynomial ℤ // ∃ G : SimpleGraph (Fin N),
    IsDS G ∧ adjPoly G = p}
  let f : Quotient (isoSetoid N) → S := Quotient.lift
    (fun G => ⟨adjPoly G.val, G.val, G.property, rfl⟩)
    (by
      intro G H h
      obtain ⟨e⟩ := (show Nonempty (G.val ≃g H.val) from h)
      exact Subtype.ext (adjPoly_eq_of_iso e))
  apply Nat.card_congr (Equiv.ofBijective f ?_)
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | _ G =>
      induction y using Quotient.inductionOn with
      | _ H =>
        intro he
        have hh : adjPoly G.val = adjPoly H.val := congrArg Subtype.val he
        exact Quotient.sound (G.property H.val hh.symm)
  · rintro ⟨p,G,hd,rfl⟩
    exact ⟨Quotient.mk (isoSetoid N) ⟨G,hd⟩, rfl⟩

end ConnectedDS
