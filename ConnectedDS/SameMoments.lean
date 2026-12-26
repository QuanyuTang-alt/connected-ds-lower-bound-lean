module

public import ConnectedDS.FullMoments
public import ConnectedDS.InputRecovery
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Marked.Same
variable {V W K : Type} [Fintype V] [Fintype W] {P : Marked V K} {Q : Marked W K}

theorem moments (h : P.Same Q) (m : ℕ) : Input.EqualMoments P Q m := by
  obtain ⟨e,he⟩ := h
  have hs (k : K) (v : V) : marks P.sets k v = marks Q.sets k (e v) := by
    by_cases hv : v ∈ P.sets k <;> simp [marks,← he,hv]
  have ha (v w : V) : P.graph.adjMatrix ℤ v w = Q.graph.adjMatrix ℤ (e v) (e w) := by
    by_cases hv : P.graph.Adj v w <;> simp [SimpleGraph.adjMatrix_apply,e.map_rel_iff,hv]
  have hw (n : ℕ) (k : K) (v : V) :
      walk (P.graph.adjMatrix ℤ) (marks P.sets) (n,k) v =
      walk (Q.graph.adjMatrix ℤ) (marks Q.sets) (n,k) (e v) := by
    induction n generalizing v with
    | zero => simp only [walk,pow_zero,one_mulVec,hs]
    | succ n ih =>
      rw [walk_succ _ _ (n,k),walk_succ _ _ (n,k),mulVec,dotProduct,mulVec,dotProduct,
        ← Equiv.sum_comp e.toEquiv]
      exact sum_congr rfl fun w _ => congrArg₂ (· * ·) (ha v w) (ih w)
  intro n _ i j
  rw [moment,moment,dotProduct,dotProduct,← Equiv.sum_comp e.toEquiv]
  exact sum_congr rfl fun w _ => congrArg₂ (· * ·) (hs i w) (hw n j w)

theorem units [DecidableEq V] [DecidableEq W] (h : P.Same Q)
    (hu : Border.Units (Q.graph.adjMatrix ℤ)) : Border.Units (P.graph.adjMatrix ℤ) := by
  obtain ⟨e,_⟩ := h
  intro s hs
  have he : Matrix.reindex e.toEquiv e.toEquiv (Border.signed s (P.graph.adjMatrix ℤ)) =
      Border.signed s (Q.graph.adjMatrix ℤ) := by
    rw [← e.reindex_adjMatrix ℤ]
    ext i j
    simp only [Border.signed,reindex_apply,submatrix_apply,Matrix.add_apply,Matrix.one_apply,
      Matrix.smul_apply,e.toEquiv.symm.injective.eq_iff]
    by_cases hij : i = j <;> simp only [hij,ite_true,ite_false] <;> rfl
  have hi := hu s hs
  rwa [← he,det_reindex_self] at hi
end Marked.Same
end ConnectedDS
