module

public import ConnectedDS.ChainTags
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
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {A B C : Set V} {r n b : ℕ}

@[expose] def Triple (P : Marked V (Tags b)) (r : ℕ) :=
  Matching P.graph (P.sets (.inl 0)) (P.sets (.inl 1)) (P.sets (.inl 2)) r

omit [Fintype V] [DecidableEq V] in
theorem Arranged.iso {P : Marked V (Tags b)} {e : Vertex (Fin n) r ≃ V}
    (h : Arranged P.graph (P.sets (.inl 0)) (P.sets (.inl 1)) (P.sets (.inl 2)) e) :
    (model (P.graph.comap (e ∘ Sum.inl)) (fun i => e ⁻¹' P.sets (.inr i))).Same P := by
  let M := model (P.graph.comap (e ∘ Sum.inl)) (fun i => e ⁻¹' P.sets (.inr i))
  have he (i j : Vertex (Fin n) r) : P.graph.Adj (e i) (e j) ↔ M.graph.Adj i j := by
    rcases i with i|(i|i)
    · rcases j with j|(j|j)
      · exact (model_active (P.graph.comap (e ∘ Sum.inl)) (fun k : Extra b => e ⁻¹' P.sets (.inr k)) i j).symm
      · rw [P.graph.adj_comm,M.graph.adj_comm]
        exact (h.middle j _).trans (model_mid _ _ j _).symm
      · rw [P.graph.adj_comm,M.graph.adj_comm]
        exact (h.tip j _).trans (model_tip _ _ j _).symm
    · exact (h.middle i j).trans (model_mid _ _ i _).symm
    · exact (h.tip i j).trans (model_tip _ _ i _).symm
  refine ⟨{ toEquiv := e, map_rel_iff' := he _ _ },?_⟩
  rintro (i|i) v
  · fin_cases i
    · exact h.a v
    · exact h.b v
    · exact h.c v
  · rfl

theorem Covers.from_triple {P : Marked V (Tags b)} {S : Finset (Exterior n r b)}
    (h : Covers S) (ht : Triple P r) (hu : Border.Units (P.graph.adjMatrix ℤ))
    (hv : Fintype.card V = n+3*r) : ∃ Q ∈ S, Q.Same P := by
  obtain ⟨e,he⟩ := Matching.arrange ht hu hv
  have hm := Arranged.iso (P := P) he
  have hH : (P.graph.comap (e ∘ Sum.inl)).comap Sum.inl ∈ unitSet n := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    obtain ⟨f,_⟩ := hm
    have hh := Border.Units.map f.symm hu
    rw [model_matrix,body_units] at hh
    exact hh
  obtain ⟨Q,hQ,hq⟩ := h _ hH (fun i => e ⁻¹' P.sets (.inr i))
  exact ⟨Q,hQ,hq.trans hm⟩

theorem Valid.units {P : Exterior n r b} {D : ℝ} (h : Valid P D) :
    Border.Units (P.graph.adjMatrix ℤ) := by
  obtain ⟨_,H,Z,rfl,hH,_⟩ := h
  rw [model_matrix,body_units]
  exact (mem_filter.mp hH).2

end Input
end ConnectedDS
