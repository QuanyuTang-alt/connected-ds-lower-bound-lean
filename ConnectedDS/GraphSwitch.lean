module

public import ConnectedDS.Instrument
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Reader

namespace Arms

set_option linter.unusedSectionVars false

open Border

variable {V W U K : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K]

variable {L H : Type} [Fintype L] [DecidableEq L] [Fintype H] [DecidableEq H]
  {p : L × K → ℕ} {n τ d : ℝ} {P : Marked V K}

set_option synthInstance.maxSize 4096

theorem same_order {G : SimpleGraph V} {H : SimpleGraph W}
    (h : spectrum G = spectrum H) : Fintype.card V = Fintype.card W := by
  have ht := congrArg Polynomial.natDegree h
  simpa only [spectrum,charpoly_natDegree_eq_dim] using ht

theorem pull_char (A : Matrix V V ℤ) (e : U ≃ V) :
    (A.submatrix e e).charpoly = A.charpoly := by
  simpa only [reindex_apply,Equiv.symm_symm] using charpoly_reindex e.symm A

theorem same_shift {G : SimpleGraph V} {H : SimpleGraph W}
    (h : spectrum G = spectrum H) (e : U ≃ V) (f : U ≃ W) :
    Nonempty (Switch ((graphM G).submatrix e e) ((graphM H).submatrix f f)) := by
  let A := (G.adjMatrix ℤ).submatrix e e
  let B := (H.adjMatrix ℤ).submatrix f f
  have hh : A.charpoly = B.charpoly := by
    unfold A B
    rw [pull_char,pull_char]
    exact h
  have ht : (realM A).charpoly = (realM B).charpoly := by
    rw [realM,realM,charpoly_map,charpoly_map,hh]
  have ha : (realM A).IsHermitian := by
    rw [Matrix.IsHermitian,conjTranspose_eq_transpose_of_trivial,realM,
      ← Matrix.transpose_map,show Aᵀ = A from ((adjacency_graph G).reindex e).symm]
  have hb : (realM B).IsHermitian := by
    rw [Matrix.IsHermitian,conjTranspose_eq_transpose_of_trivial,realM,
      ← Matrix.transpose_map,show Bᵀ = B from ((adjacency_graph H).reindex f).symm]
  obtain ⟨S⟩ := Switch.cospec ha hb ht
  rw [graphM,graphM,raise_pull _ _ e.injective,raise_pull _ _ f.injective]
  refine ⟨⟨S.O,S.orth,S.full,?_⟩⟩
  change (1+realM B) * S.O = S.O * (1+realM A)
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,S.act]

theorem iso_of_graphM {G : SimpleGraph V} {H : SimpleGraph W}
    (e : U ≃ V) (f : U ≃ W)
    (h : (graphM G).submatrix e e = (graphM H).submatrix f f) :
    Nonempty (G ≃g H) := by
  refine ⟨⟨e.symm.trans f,?_⟩⟩
  intro i j
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  have hh : graphM G (e i) (e j) = graphM H (f i) (f j) :=
    congrArg (fun M : Matrix U U ℝ => M i j) h
  simp [graph_iff,hh]

end Arms

end Reader
end ConnectedDS
