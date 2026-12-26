module

public import ConnectedDS.ApplyReader
public import ConnectedDS.DeviceWidth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Real Filter Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Sizing

open Reader Input
variable {N y k n r q : ℕ}

open Reader.Arms Reader.Dial
set_option synthInstance.maxSize 4096

/-- Interface at the boundary of the spectral reconstruction argument. -/
structure Certified {W K : Type} [Fintype W] (N y k : ℕ) (H : Marked W K) : Prop where
  small : (Fintype.card W:ℝ) ≤ width N
  disjoint : H.DisjointMarks
  connected : H.graph.Connected
  occupied : ∀ i, (H.sets i).Nonempty
  unpack : ∀ {V : Type} [Fintype V] [DecidableEq V] (P : Marked V K) (n : ℕ),
    Fintype.card V + Fintype.card W = N → (N:ℝ)-n ≤ N/100000 →
    Bulk (graphM P.graph) n (2*(reach k:ℝ)+3+3*(y:ℝ)^1010+3*(y:ℝ)^1010) →
    Border.Units (P.graph.adjMatrix ℤ) → Cells.Unpacks P H

theorem certified {K : Type} [Fintype K] [DecidableEq K] [Nonempty K] (g : Gauge N y k) (hk : Fintype.card K ≤ y) :
    ∃ (W : Type) (_fw : Fintype W) (H : Marked W K), Certified N y k H := by
  let p := size (K := K) y
  have c : Clock p (y:ℝ) := clock_nat y g.high hk
  refine ⟨Device p,inferInstance,instrument p,reader_small g c,disjoint p,connected p,occupied p,?_⟩
  intro V _ _ P n hc hn hb hu
  let dw₀ : DecidableEq (Device p) := inferInstance
  have aux (dw : DecidableEq (Device p)) :
      @Cells.Unpacks _ _ _ _ _ _ dw P (instrument p) := by
    have he : dw = dw₀ := Subsingleton.elim _ _
    rw [he]
    intro X _ _ G
    exact instrument_unpack c g.hl g.hu hc hn (by exact_mod_cast g.norm) hb hu G
  intro X _ _ G
  exact aux (Classical.typeDecidableEq _) G

end Sizing
end ConnectedDS
