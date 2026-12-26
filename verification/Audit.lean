module

import Solution

open scoped Classical

-- Check the scope independently of the names used for the two counts.
-- Neither the representative G nor its competitors H have a connectivity condition.
example (N : ℕ) :
    ConnectedDS.count N = Nat.card {p : Polynomial ℤ // ∃ G : SimpleGraph (Fin N),
      (∀ H : SimpleGraph (Fin N), (H.adjMatrix ℤ).charpoly = (G.adjMatrix ℤ).charpoly →
        Nonempty (G ≃g H)) ∧ (G.adjMatrix ℤ).charpoly = p} :=
  ConnectedDS.count_eq_spectra N

-- These checks concern the Solution environment alone.
#print axioms ConnectedDS.adjPoly
#print axioms ConnectedDS.IsDS
#print axioms ConnectedDS.isoSetoid
#print axioms ConnectedDS.count
#print axioms ConnectedDS.adjPoly_eq_iff_eigenvalues_eq
#print axioms ConnectedDS.isDS_iff_all_finite
#print axioms ConnectedDS.count_eq_spectra
#print axioms ConnectedDS.connectedCount
#print axioms ConnectedDS.connectedCount_le_count
#print axioms ConnectedDS.Scheme.trials
#print axioms ConnectedDS.Scheme.lower
#print axioms ConnectedDS.main
