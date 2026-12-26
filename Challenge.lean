module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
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

/-- Forget labellings among all DS graphs, including disconnected graphs. -/
@[expose] def isoSetoid (N : ℕ) :
    Setoid {G : SimpleGraph (Fin N) // IsDS G} where
  r G H := Nonempty (G.val ≃g H.val)
  iseqv := {
    refl := fun _ => ⟨.refl⟩
    symm := fun ⟨e⟩ => ⟨e.symm⟩
    trans := fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩
  }

/-- The manuscript’s D_N, counting each isomorphism class of DS graphs once. -/
@[expose] noncomputable def count (N : ℕ) : ℕ :=
  Nat.card (Quotient (isoSetoid N))

/-- Tang and Wang, theorem `thm:count`. The outer logarithm has base two,
and the logarithm in the error term is natural. -/
theorem main :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      (N.choose 2 : ℝ) - C * (N : ℝ)^2 / Real.sqrt (Real.log N) ≤
        Real.logb 2 (count N : ℝ) := by
  sorry

end ConnectedDS
