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

abbrev firstA (p : L × K → ℕ) (i : K) : Device p := .inl (.inl (.inl (.inr i)))
abbrev firstB (p : L × K → ℕ) (i : K) : Device p := .inl (.inl (.inl (.inl (.inr i))))
abbrev firstU (p : L × K → ℕ) (i : K) : Device p := .inl (.inl (.inr (.inl i)))
abbrev firstR (p : L × K → ℕ) (i : K) : Device p := .inl (.inl (.inr (.inr i)))

theorem connected (p : L × K → ℕ) [Nonempty K] : (instrument p).graph.Connected := by
  obtain ⟨o⟩ := ‹Nonempty K›
  apply (instrument p).graph.connected_iff_exists_forall_reachable.mpr
  refine ⟨port p o,?_⟩
  have step (x y : Device p) (h : deviceM p x y = 1) :
      (instrument p).graph.Reachable x y := by
    by_cases hxy : x=y
    · subst y;exact .rfl
    exact SimpleGraph.Adj.reachable (show (instrument p).graph.Adj x y from ⟨hxy,h⟩)
  have star (i : K) : (instrument p).graph.Reachable (port p o) (port p i) := by
    apply step
    change raise (hubAdj K) (.inr o) (.inr i) = 1
    by_cases he : o=i <;> simp [hubAdj,grow,clique,raise_apply,he]
  have ha (i : K) : (instrument p).graph.Reachable (port p o) (firstA p i) := by
    refine (star i).trans (step _ _ ?_)
    change raise (hubAdj K) _ _ = 1
    simp [raise_apply,hubAdj,grow]
  have hb (i : K) : (instrument p).graph.Reachable (port p o) (firstB p i) := by
    refine (ha i).trans (step _ _ ?_)
    change raise (hubAdj K) _ _ = 1
    simp [raise_apply,hubAdj,grow,tips,path]
  have hu (i : K) : (instrument p).graph.Reachable (port p o) (firstU p i) := by
    refine (star i).trans (step _ _ ?_)
    change raise (hubAdj K) _ _ = 1
    simp [raise_apply,hubAdj,grow]
  rintro (((((i|i)|i)|(i|i))|i)|v)
  · refine (hb i).trans (step _ _ ?_)
    change raise (hubAdj K) _ _ = 1
    simp [raise_apply,hubAdj,grow,tips,path]
  · exact hb i
  · exact ha i
  · exact hu i
  · refine (hu i).trans (step _ _ ?_)
    change raise (hubAdj K) _ _ = 1
    simp [raise_apply,hubAdj,grow,tips,edge]
  · exact star i
  refine (star v.1.2).trans (step _ _ ?_)
  change direct ((Sum.inr : K → Hub K) ∘ Prod.snd) (.inr v.1.2) v.1 = 1
  simp [direct]

end Arms

end Reader
end ConnectedDS
