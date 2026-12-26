module

public import ConnectedDS.GraphSwitch
public import ConnectedDS.InstrumentForm
public import ConnectedDS.InstrumentConnected
public import ConnectedDS.Reassemble
public import ConnectedDS.DialReady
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

theorem unpacks (P : Marked V K) (q : Ready p n τ d) (hb : Base (base P) n τ)
    (hd : 2 + (Fintype.card K:ℝ) ≤ d) (hc : (Fintype.card (Space (Core V K) p):ℝ) = n)
    (hu : Border.Units (P.graph.adjMatrix ℤ)) : Cells.Unpacks P (instrument p) := by
  intro X _ _ G hg
  have hn : Fintype.card X = Fintype.card (Space (Core V K) p) :=
    (same_order hg).trans (Fintype.card_congr (unpack V p).symm)
  let f := Fintype.equivOfCardEq hn.symm
  have hs := same_shift hg.symm (unpack V p) f
  rw [attach_matrix] at hs
  obtain ⟨S⟩ := hs
  have hf := support hu q.large
  obtain ⟨Q,hq,e,he⟩ := read q hb hd hc (support_dec hf) (switch_dec S)
    ((graph_bit G).pull f) rfl
  have he' : (graphM G).submatrix (e.trans f) (e.trans f) = whole Q p := he
  have ht := same_shift hg.symm (unpack V p) (e.trans f)
  rw [attach_matrix,he'] at ht
  obtain ⟨T⟩ := ht
  exact ⟨Q,hq,transfer_units hu q.large T,iso_of_graphM (unpack V p) (e.trans f)
    ((attach_matrix Q p).trans he'.symm)⟩

end Arms

end Reader
end ConnectedDS
