module

public import ConnectedDS.EngineBounds
public import ConnectedDS.BoardReader
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Filter Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

open Cells
namespace Scheme
variable {S : Scheme} {K R D W : Type} {d : ℕ}

open Sizing Input Real
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

variable {N n y k l v : ℕ} [Fintype R] [Fintype D] [Fintype W] {U : S.Values}

theorem run_machine {T : S.Machine (Tags l) R D} (hc : Encodes T U)
    (hl : 20000 ≤ l) (g : Gauge N y k) (h : S.Rounded N)
    (hq : 2000 ≤ S.q) (hw : 11000000 ≤ log N)
    (ht : (100000*allowance v)*width N ≤ N)
    (hs : S.Separated U N (Tags l))
    (hr : Fintype.card R ≤ y)
    (hp : Fintype.card (Ports (Tags l) R D S.q) ≤ y)
    (hm : Fintype.card (Cells.Site S.B R) ≤ v*S.r)
    (hd : Fintype.card (Code R D S.q) ≤ S.q^7) : Achieved N l v := by
  obtain ⟨W,fw,H,cr⟩ := certified g hp
  obtain ⟨n,e⟩ := allocate g h hm cr.small ht
  obtain ⟨A,C,hf⟩ := e.window.families hl
  have hb := h.addressable hw g.pos (blocks_fit e)
  have ht' := prepared (H := H) T g cr hr e.tiny (order_trial e) hb hf
  exact achieve e hf ht' hc hs (entropy_bound g.pos e.room hd (by omega)
    (h.q_power g.pos.le (by decide)))

end Scheme
end ConnectedDS
