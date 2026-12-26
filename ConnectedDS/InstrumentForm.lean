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

@[expose] def unpack (V : Type) (p : L × K → ℕ) : Space (Core V K) p ≃ V ⊕ Device p :=
  (Equiv.sumCongr (Equiv.sumAssoc V (Tips K) K) (Equiv.refl (Cloud p))).trans
    (Equiv.sumAssoc V (Hub K) (Cloud p))

theorem inner (P : Marked V K) (p : L × K → ℕ) (u v : Device p) :
    whole P p ((unpack V p).symm (.inr u)) ((unpack V p).symm (.inr v)) = deviceM p u v := by
  rcases u with ((u|u)|u) <;> rcases v with ((v|v)|v) <;>
    simp [unpack,whole,Reader.join,plug,direct,deviceM,base,baseMat,raise_apply,
      hubAdj,core,grow,start,stack,arm,Function.swap]

theorem graph_left (P : Marked V K) (p : L × K → ℕ) (i j : V) :
    graphM (P.attach (instrument p)) (.inl i) (.inl j) =
      whole P p ((unpack V p).symm (.inl i)) ((unpack V p).symm (.inl j)) := by
  rw [graphM,raise_apply,Marked.attach,join_matrix _ _ _ _ (disjoint _)]
  simp [unpack,whole,Reader.join,plug,base,baseMat,raise_apply,core,grow,arm]

theorem graph_right (P : Marked V K) (p : L × K → ℕ) (u v : Device p) :
    graphM (P.attach (instrument p)) (.inr u) (.inr v) =
      whole P p ((unpack V p).symm (.inr u)) ((unpack V p).symm (.inr v)) := by
  rw [inner,← drawn_eq (device_bit p)]
  rw [graphM,raise_apply,Marked.attach,join_matrix _ _ _ _ (disjoint _)]
  rw [fromBlocks_apply₂₂,graphM,raise_apply,SimpleGraph.adjMatrix_apply,SimpleGraph.adjMatrix_apply]
  by_cases h : (drawn (device_bit p)).Adj u v <;> simp [instrument,h]

theorem graph_cross (P : Marked V K) (p : L × K → ℕ) (i : V) (v : Device p) :
    graphM (P.attach (instrument p)) (.inl i) (.inr v) =
      whole P p ((unpack V p).symm (.inl i)) ((unpack V p).symm (.inr v)) := by
  rw [graphM,raise_apply,Marked.attach,join_matrix _ _ _ _ (disjoint _),fromBlocks_apply₁₂,
    join_cross _ _ (disjoint _)]
  rcases v with (((((v|v)|v)|(v|v))|v)|v) <;>
    simp [instrument,mark,unpack,whole,Reader.join,plug,base,baseMat,raise_apply,core,grow,
      arm,tipCols,headCols,start,stack,ConnectedDS.incidence,marks,direct]

theorem attach_matrix (P : Marked V K) (p : L × K → ℕ) :
    (graphM (P.attach (instrument p))).submatrix (unpack V p) (unpack V p) = whole P p := by
  ext i j
  obtain ⟨i,rfl⟩ := (unpack V p).symm.surjective i
  obtain ⟨j,rfl⟩ := (unpack V p).symm.surjective j
  rw [submatrix_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rcases i with i|i <;> rcases j with j|j
  · exact graph_left P p _ _
  · exact graph_cross P p _ _
  · rw [(graph_bit _).symm,(whole_binary _ _).symm]
    exact graph_cross P p _ _
  exact graph_right P p _ _

end Arms

end Reader
end ConnectedDS
