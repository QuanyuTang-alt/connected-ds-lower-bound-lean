module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic

public section
open scoped Classical
open Filter

namespace ConnectedDS

/-- Characteristic polynomial of the ordinary 0-1 adjacency matrix. -/
@[expose] noncomputable def adjPoly {N : ℕ} (G : SimpleGraph (Fin N)) : Polynomial ℤ :=
  (G.adjMatrix ℤ).charpoly

/-- Every simple graph with the same adjacency characteristic polynomial is
isomorphic to G. In particular, the competitor need not be connected. -/
@[expose] def IsDS {N : ℕ} (G : SimpleGraph (Fin N)) : Prop :=
  ∀ H : SimpleGraph (Fin N), adjPoly H = adjPoly G → Nonempty (G ≃g H)

/-- Forget labellings among the connected graphs determined by their spectra. -/
@[expose] def isoSetoid (N : ℕ) :
    Setoid {G : SimpleGraph (Fin N) // G.Connected ∧ IsDS G} where
  r G H := Nonempty (G.val ≃g H.val)
  iseqv := {
    refl := fun _ => ⟨.refl⟩
    symm := fun ⟨e⟩ => ⟨e.symm⟩
    trans := fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩
  }

/-- Number of isomorphism classes, with no weight for the number of labellings. -/
@[expose] noncomputable def count (N : ℕ) : ℕ :=
  Nat.card (Quotient (isoSetoid N))

/-- The lower bound of Tang and Wang. The logarithm is natural, the
exponential is a real power, and one constant works for all large orders. -/
theorem main :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      (2 : ℝ) ^ ((N.choose 2 : ℝ) - C * (N : ℝ)^2 / Real.sqrt (Real.log N)) ≤
        (count N : ℝ) := by
  sorry

end ConnectedDS
