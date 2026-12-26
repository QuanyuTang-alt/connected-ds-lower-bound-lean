module

public import ConnectedDS.CoreSupport
public import ConnectedDS.Identification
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

abbrev Hub (K : Type) := Tips K ⊕ K
abbrev Device {L K : Type} (p : L × K → ℕ) := Space (Hub K) p

@[expose] def graphM (G : SimpleGraph V) := raise (G.adjMatrix ℤ)

theorem graph_bit (G : SimpleGraph V) : Reader.Binary (graphM G) :=
  raise_binary (adjacency_graph G)

theorem graph_iff (G : SimpleGraph V) (i j : V) :
    G.Adj i j ↔ i ≠ j ∧ graphM G i j = 1 := by
  by_cases he : i=j
  · subst i;simp
  by_cases ha : G.Adj i j <;> simp [graphM,raise_apply,SimpleGraph.adjMatrix_apply,he,ha]

@[expose] def drawn {M : Matrix V V ℝ} (h : Reader.Binary M) : SimpleGraph V where
  Adj i j := i ≠ j ∧ M i j = 1
  symm := ⟨fun {i j} ha => ⟨ha.1.symm,(h.symm j i).trans ha.2⟩⟩
  loopless := ⟨fun _ hi => hi.1 rfl⟩

theorem drawn_eq {M : Matrix V V ℝ} (h : Reader.Binary M) : graphM (drawn h) = M := by
  ext i j
  by_cases he : i=j
  · subst i;exact ((graph_bit _).diag _).trans (h.diag _).symm
  rw [graphM,raise_apply,SimpleGraph.adjMatrix_apply]
  rcases h.bit i j with hh|hh <;> simp [drawn,he,hh]

@[expose] def hubAdj (K : Type) [DecidableEq K] : Matrix (Hub K) (Hub K) ℤ :=
  grow (tips K) (fromRows (fromRows 0 1) (fromRows 1 0)) (clique K)

theorem hub_good : Adjacency (hubAdj K) :=
  tips_good.grow clique_good ((binary_zero.rows binary_one).rows (binary_one.rows binary_zero))

@[expose] def deviceM (p : L × K → ℕ) :=
  Reader.join p (raise (hubAdj K)) (Sum.inr ∘ Prod.snd)

theorem device_bit (p : L × K → ℕ) : Reader.Binary (deviceM p) :=
  plug_binary (raise_binary hub_good) (direct_bit _)

abbrev mark (p : L × K → ℕ) (i : K) : Device p := .inl (.inl (.inl (.inl (.inl i))))
abbrev port (p : L × K → ℕ) (i : K) : Device p := .inl (.inr i)

@[expose] def instrument (p : L × K → ℕ) : Marked (Device p) K :=
  ⟨drawn (device_bit p),fun i => {mark p i}⟩

theorem disjoint (p : L × K → ℕ) : (instrument p).DisjointMarks := by
  intro i j w hi hj
  have he : mark p i = mark p j := Eq.trans (Eq.symm hi) hj
  simpa [mark] using he

theorem occupied (p : L × K → ℕ) (i : K) : ((instrument p).sets i).Nonempty :=
  ⟨mark p i,rfl⟩

theorem device_order (p : L × K → ℕ) :
    Fintype.card (Device p) = 6*Fintype.card K + ∑ i, p i := by
  rw [space_card]
  simp [Hub,Tips,Triple];ring

end Arms

end Reader
end ConnectedDS
