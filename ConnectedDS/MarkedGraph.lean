module

public import ConnectedDS.Gram

public section
open scoped Classical
namespace ConnectedDS

variable {V K : Type}

/-- Columns of the incidence matrix of an ordered family of subsets. -/
@[expose] noncomputable def marks (S : K → Set V) (k : K) (v : V) : ℤ :=
  if v ∈ S k then 1 else 0

private theorem mark_nonneg (S : K → Set V) (k : K) (v : V) : 0 ≤ marks S k v := by
  unfold marks
  split <;> decide

private theorem adj_nonneg (G : SimpleGraph V) (i j : V) : 0 ≤ G.adjMatrix ℤ i j := by
  rw [SimpleGraph.adjMatrix_apply]
  split <;> decide

/-- The marked graph version of the Gram argument. Only the first graph
is assumed generating. Each set must be preserved with its original index. -/
theorem iso_of_moments [Fintype V] (G H : SimpleGraph V) (S T : K → Set V)
    (gen : Generates (walk (G.adjMatrix ℤ) (marks S)))
    (hm : ∀ d i j, moment (G.adjMatrix ℤ) (marks S) d i j =
      moment (H.adjMatrix ℤ) (marks T) d i j) :
    ∃ e : G ≃g H, ∀ k v, v ∈ S k ↔ e v ∈ T k := by
  obtain ⟨e, he, hem⟩ := recover_marked
    (X := G.adjMatrix ℤ) (Z := H.adjMatrix ℤ)
    (by simp) (by simp) (adj_nonneg G) (adj_nonneg H)
    (mark_nonneg S) (mark_nonneg T) gen hm
  have hadj : ∀ v w, H.Adj (e v) (e w) ↔ G.Adj v w := by
    intro v w
    have h := congrArg (fun z : ℤ => z = 1) (he v w)
    simpa [SimpleGraph.adjMatrix_apply] using (Iff.of_eq h.symm)
  let iso : G ≃g H := { toEquiv := e, map_rel_iff' := hadj _ _ }
  refine ⟨iso, ?_⟩
  intro k v
  change v ∈ S k ↔ e v ∈ T k
  have h := congrArg (fun z : ℤ => z = 1) (hem k v)
  simpa [marks] using (Iff.of_eq h)

end ConnectedDS
