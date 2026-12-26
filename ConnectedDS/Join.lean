module

public import ConnectedDS.MarkedGraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

public section
open Matrix
open scoped Classical
namespace ConnectedDS

variable {V W K : Type}

/-- The join on a disjoint union, connecting vertices which share a mark. -/
@[expose] def join (G : SimpleGraph V) (H : SimpleGraph W) (S : K → Set V) (T : K → Set W) :
    SimpleGraph (V ⊕ W) where
  Adj
    | .inl v, .inl w => G.Adj v w
    | .inr v, .inr w => H.Adj v w
    | .inl v, .inr w => ∃ k, v ∈ S k ∧ w ∈ T k
    | .inr w, .inl v => ∃ k, v ∈ S k ∧ w ∈ T k
  symm := by
    constructor
    rintro (v | v) (w | w) h
    · exact SimpleGraph.Adj.symm h
    · exact h
    · exact h
    · exact SimpleGraph.Adj.symm h
  loopless := by
    constructor
    rintro (v | v)
    · exact G.loopless.irrefl v
    · exact H.loopless.irrefl v

/-- Isomorphisms preserving each marked set glue to an isomorphism of joins. -/
def joinIso {G G' : SimpleGraph V} {H H' : SimpleGraph W}
    {S S' : K → Set V} {T T' : K → Set W}
    (g : G ≃g G') (h : H ≃g H')
    (hs : ∀ k v, v ∈ S k ↔ g v ∈ S' k) (ht : ∀ k w, w ∈ T k ↔ h w ∈ T' k) :
    join G H S T ≃g join G' H' S' T' where
  toEquiv := Equiv.sumCongr g.toEquiv h.toEquiv
  map_rel_iff' := by
    rintro (v | v) (w | w)
    · exact g.map_rel_iff
    · change (∃ k, g v ∈ S' k ∧ h w ∈ T' k) ↔ ∃ k, v ∈ S k ∧ w ∈ T k
      simp only [← hs, ← ht]
    · change (∃ k, g w ∈ S' k ∧ h v ∈ T' k) ↔ ∃ k, w ∈ S k ∧ v ∈ T k
      simp only [← hs, ← ht]
    · exact h.map_rel_iff

/-- Generation excludes an entire component disjoint from all the marks. -/
theorem reaches_mark [Fintype V] (G : SimpleGraph V) (S : K → Set V)
    (gen : Generates (walk (G.adjMatrix ℤ) (marks S))) (v : V) :
    ∃ u, G.Reachable v u ∧ ∃ k, u ∈ S k := by
  by_contra! h
  have hz (k : K) (n : ℕ) : ∀ u, G.Reachable v u →
      walk (G.adjMatrix ℤ) (marks S) (n,k) u = 0 := by
    induction n with
    | zero =>
      intro u hu
      simp [walk, marks, h u hu k]
    | succ n ih =>
      intro u hu
      rw [walk_succ _ _ (n,k)]
      change ∑ i, G.adjMatrix ℤ u i * walk (G.adjMatrix ℤ) (marks S) (n,k) i = 0
      apply Finset.sum_eq_zero
      intro i _
      by_cases ha : G.Adj u i
      · rw [ih i (hu.trans ha.reachable), mul_zero]
      · simp [SimpleGraph.adjMatrix_apply, ha]
  obtain ⟨s, c, hc⟩ := gen v
  have h0 : mix (walk (G.adjMatrix ℤ) (marks S)) s c v = 0 := by
    rw [mix, Finset.sum_apply]
    apply Finset.sum_eq_zero
    rintro ⟨n,k⟩ _
    rw [Pi.smul_apply, hz k n v .rfl, smul_zero]
  rw [hc, Pi.single_eq_same] at h0
  exact one_ne_zero h0

/-- The exterior need not be connected. Each of its components is linked
to the connected attachment by a nonempty mark. -/
theorem join_connected [Fintype V] (G : SimpleGraph V) (H : SimpleGraph W)
    (S : K → Set V) (T : K → Set W)
    (gen : Generates (walk (G.adjMatrix ℤ) (marks S)))
    (hc : H.Connected) (ht : ∀ k, (T k).Nonempty) : (join G H S T).Connected := by
  let f : G →g join G H S T := { toFun := Sum.inl, map_rel' := fun h => h }
  let g : H →g join G H S T := { toFun := Sum.inr, map_rel' := fun h => h }
  obtain ⟨a, ha⟩ := H.connected_iff_exists_forall_reachable.mp hc
  apply (join G H S T).connected_iff_exists_forall_reachable.mpr
  refine ⟨Sum.inr a, ?_⟩
  rintro (v | w)
  · obtain ⟨u, hu, k, hk⟩ := reaches_mark G S gen v
    obtain ⟨b, hb⟩ := ht k
    have edge : (join G H S T).Adj (Sum.inr b) (Sum.inl u) := ⟨k, hk, hb⟩
    exact ((ha b).map g).trans (edge.reachable.trans (hu.symm.map f))
  · exact (ha w).map g

/-- The mark incidence matrix, with the sets as columns. -/
@[expose] noncomputable def incidence (S : K → Set V) : Matrix V K ℤ :=
  Matrix.of fun v k => marks S k v

theorem join_cross [Fintype K] (S : K → Set V) (T : K → Set W)
    (hd : ∀ i j w, w ∈ T i → w ∈ T j → i = j) (v : V) (w : W) :
    (incidence S * (incidence T)ᵀ) v w =
      if ∃ k, v ∈ S k ∧ w ∈ T k then 1 else 0 := by
  rw [Matrix.mul_apply]
  by_cases he : ∃ k, v ∈ S k ∧ w ∈ T k
  · rw [ite_eq_left he]
    obtain ⟨k, hv, hw⟩ := he
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · simp [incidence, marks, hv, hw]
    · intro j _ hj
      have hnot : w ∉ T j := fun h => hj (hd j k w h hw)
      simp [incidence, marks, hnot]
  · rw [ite_eq_right he]
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : v ∈ S j
    · have hnot : w ∉ T j := fun hw => he ⟨j, h, hw⟩
      simp [incidence, marks, hnot]
    · simp [incidence, marks, h]

theorem join_matrix [Fintype K] (G : SimpleGraph V) (H : SimpleGraph W)
    (S : K → Set V) (T : K → Set W) (hd : ∀ i j w, w ∈ T i → w ∈ T j → i = j) :
    (join G H S T).adjMatrix ℤ =
      fromBlocks (G.adjMatrix ℤ) (incidence S * (incidence T)ᵀ)
        (incidence T * (incidence S)ᵀ) (H.adjMatrix ℤ) := by
  ext (v | v) (w | w) <;> rw [SimpleGraph.adjMatrix_apply]
  · simp [SimpleGraph.adjMatrix_apply, join]
    exact ite_cond_congr rfl
  · simp [join, join_cross S T hd]
    exact ite_cond_congr rfl
  · rw [fromBlocks_apply₂₁, ← transpose_transpose (incidence T * (incidence S)ᵀ),
      transpose_apply, transpose_mul, transpose_transpose, join_cross S T hd]
    simp [join]
    exact ite_cond_congr rfl
  · simp [SimpleGraph.adjMatrix_apply, join]
    exact ite_cond_congr rfl

end ConnectedDS
