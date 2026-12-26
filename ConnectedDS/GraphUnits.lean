module

public import ConnectedDS.Uniform
public import ConnectedDS.GraphExtension
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Polynomial Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

open Border Patterns

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {G : SimpleGraph I} {n m a b : ℕ}

omit [DecidableEq I] in
theorem null_neg {F : Type} [Field F] (M : Matrix I I F) : nullity (-M) = nullity M := by
  have h : LinearMap.ker (-M).mulVecLin = LinearMap.ker M.mulVecLin := by
    ext v
    simp
  rw [nullity,nullity,h]

theorem Patterns.Uniform.limits (h : Uniform G a) : Limits (G.adjMatrix ℤ) a := by
  intro s hs p hp
  let φ := eval₂RingHom (Int.castRingHom (ZMod p)) (-(s:ZMod p))
  have ht := h (ZMod p) inferInstance φ
  rcases sign_cases hs with rfl|rfl
  · have he : (charmatrix (G.adjMatrix ℤ)).map φ = -reduceM p (signed 1 (G.adjMatrix ℤ)) := by
      ext i j
      by_cases hij : i = j <;> simp [φ,signed,reduceM,hij]
      split <;> simp
    rwa [he,null_neg] at ht
  · have he : (charmatrix (G.adjMatrix ℤ)).map φ = reduceM p (signed (-1) (G.adjMatrix ℤ)) := by
      ext i j
      by_cases hij : i = j <;> simp [φ,signed,reduceM,hij]
      split <;> simp
    rwa [he] at ht

@[expose] def unitSet (n : ℕ) :=
  univ.filter fun G : SimpleGraph (Fin n) => Units (G.adjMatrix ℤ)

theorem Border.Units.map {H : SimpleGraph J} (e : G ≃g H) (h : Units (G.adjMatrix ℤ)) :
    Units (H.adjMatrix ℤ) := by
  intro s hs
  have he : signed s (H.adjMatrix ℤ) = reindex e.toEquiv e.toEquiv (signed s (G.adjMatrix ℤ)) := by
    rw [← e.reindex_adjMatrix ℤ]
    let f := e.toEquiv.symm
    change 1 + s • (G.adjMatrix ℤ).submatrix f f =
      (1 + s • G.adjMatrix ℤ).submatrix f f
    ext i j
    simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.submatrix_apply,Matrix.one_apply,
      f.injective.eq_iff]
  rw [he,det_reindex_self]
  exact h s hs

theorem extend_unit {G : SimpleGraph (Fin m)} (h : Uniform G a) (hn : m+3*a+10 ≤ n)
    (hb : (n^2)^(a+a+1) < 2^b) :
    ∃ H ∈ unitSet (m+overhead a b), ∃ f : Fin m → Fin (m+overhead a b), H.comap f = G := by
  obtain ⟨J,fj,dj,Y,hc,hy,⟨f,_,hf⟩,hu⟩ := graph_extension (adjacency_graph G) h.limits
    (by simpa using hn) hb
  let _ := fj
  let _ := dj
  let e : J ≃ Fin (m+overhead a b) := Fintype.equivFinOfCardEq (by simpa using hc)
  let E := SimpleGraph.Iso.map e hy.graph
  have hu' : Units (hy.graph.adjMatrix ℤ) := by rw [hy.matrix];exact hu
  refine ⟨hy.graph.map e,mem_filter.mpr ⟨mem_univ _,hu'.map E⟩,E ∘ f,?_⟩
  ext i j
  change (hy.graph.map e).Adj (E (f i)) (E (f j)) ↔ _
  rw [E.map_rel_iff]
  change Y (f i) (f j) = 1 ↔ _
  rw [hf,SimpleGraph.adjMatrix_apply]
  by_cases hg : G.Adj i j <;> simp [hg]

end ConnectedDS
