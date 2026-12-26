module

public import ConnectedDS.BulkReader
public import ConnectedDS.UnpackReader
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

variable {N : ℕ} {x m : ℝ}

theorem instrument_unpack {p : Dial.Spot K → ℕ} (c : Dial.Clock p x)
    (hl : x^2000 ≤ N) (hr : (N:ℝ) ≤ x^2001)
    (hc : Fintype.card V + Fintype.card (Device p) = N)
    (hm : (N:ℝ)-m ≤ N/100000) (hd : d ≤ x^1006)
    (h : Bulk (graphM P.graph) m (2*d+3+3*x^1010+3*x^1010))
    (hu : Border.Units (P.graph.adjMatrix ℤ)) : Cells.Unpacks P (instrument p) := by
  have he : Fintype.card (Space (Core V K) p) = N :=
    (Fintype.card_congr (unpack V p)).trans (Fintype.card_sum.trans hc)
  have hs : Fintype.card (Core V K) ≤ N := by
    rw [space_card] at he;omega
  have hb := base_estimate c.high hl hr (by exact_mod_cast hs) c.few hm hd h
  have hi : 2 + (Fintype.card K:ℝ) ≤ x^2 :=
    c.high.le (c.high.plus (c.high.c 2) c.cols) (c.high.dn 2)
  intro X _ _ G
  exact unpacks P (c.ready hl hr) hb hi (by exact_mod_cast he) hu G

end Arms

end Reader
end ConnectedDS
