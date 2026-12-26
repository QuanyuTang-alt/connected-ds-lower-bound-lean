module

public import ConnectedDS.Join

public section
open scoped Classical
namespace ConnectedDS

/-- A graph with an ordered family of possibly overlapping vertex sets. -/
structure Marked (V K : Type) where
  graph : SimpleGraph V
  sets : K → Set V

variable {V W K : Type}

/-- The ordinary characteristic polynomial on any finite vertex type. -/
@[expose] noncomputable def spectrum [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Polynomial ℤ :=
  (G.adjMatrix ℤ).charpoly

theorem spectrum_iso [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : spectrum G = spectrum H := by
  unfold spectrum
  rw [← e.reindex_adjMatrix ℤ, Matrix.charpoly_reindex]

theorem adjPoly_map [Fintype V] [DecidableEq V] {N : ℕ} (e : V ≃ Fin N) (G : SimpleGraph V) :
    adjPoly (G.map e) = spectrum G := by
  have h := (spectrum_iso (SimpleGraph.Iso.map e G)).symm
  exact h

namespace Marked

/-- The indexing set of marks is fixed pointwise. -/
@[expose] def Same (X : Marked V K) (Y : Marked W K) : Prop :=
  ∃ e : X.graph ≃g Y.graph, ∀ k v, v ∈ X.sets k ↔ e v ∈ Y.sets k

theorem Same.refl (X : Marked V K) : X.Same X := ⟨.refl, fun _ _ => Iff.rfl⟩

theorem Same.symm {X : Marked V K} {Y : Marked W K} (h : X.Same Y) : Y.Same X := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun k w => by simpa using (he k (e.symm w)).symm⟩

theorem Same.trans {U : Type} {X : Marked V K} {Y : Marked W K} {Z : Marked U K}
    (h : X.Same Y) (g : Y.Same Z) : X.Same Z := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := g
  exact ⟨e.trans f, fun k v => (he k v).trans (hf k (e v))⟩

/-- The marked isomorphism classes used for counting. -/
@[expose] def classes (V K : Type) : Setoid (Marked V K) where
  r := Same
  iseqv := ⟨Same.refl, fun h => h.symm, fun h g => h.trans g⟩

@[expose] def Generating [Fintype V] (X : Marked V K) : Prop :=
  Generates (walk (X.graph.adjMatrix ℤ) (marks X.sets))

@[expose] def attach (X : Marked V K) (Y : Marked W K) : SimpleGraph (V ⊕ W) :=
  join X.graph Y.graph X.sets Y.sets

theorem Same.attach_iso {X X' : Marked V K} {Y Y' : Marked W K}
    (h : X.Same X') (g : Y.Same Y') :
    Nonempty (X.attach Y ≃g X'.attach Y') := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := g
  exact ⟨joinIso e f he hf⟩

theorem Generating.attach_connected [Fintype V] {X : Marked V K} {Y : Marked W K}
    (h : X.Generating) (connected : Y.graph.Connected) (nonempty : ∀ k, (Y.sets k).Nonempty) :
    (X.attach Y).Connected :=
  join_connected _ _ _ _ h connected nonempty

/-- A comparison family can be represented by one marked graph per class. -/
@[expose] def Irredundant (B : Finset (Marked V K)) : Prop :=
  ∀ X ∈ B, ∀ Y ∈ B, X.Same Y → X = Y

end Marked
end ConnectedDS
