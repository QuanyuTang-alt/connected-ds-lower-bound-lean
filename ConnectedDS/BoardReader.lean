module

public import ConnectedDS.CertifiedReader
public import ConnectedDS.BulkInput
public import ConnectedDS.SparsePanel
public import ConnectedDS.TrialSetup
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

set_option linter.unusedSectionVars false

open Sizing Input
variable {N n k y l r B : ℕ} {L X : Type} [Fintype R] [Fintype D] [Fintype X] [DecidableEq X]

abbrev Ports (K R D : Type) (d : ℕ) := K ⊕ Cells.Extra R D d

variable [Fintype W]

theorem certified_board {P : Marked X K} {H : Cells.Reader W K R D d}
    (T : Board B R K L D) (a : Fin B → L) (g : Gauge N y k)
    (c : Certified N y k H) (hr : Fintype.card R ≤ y) (hn : (N:ℝ)-n ≤ N/100000)
    (he : Fintype.card X + Fintype.card (Mount B R W) = N)
    (hm : Reader.Bulk (Reader.Arms.graphM P.graph) n (2*(reach k:ℝ)+3+3*(y:ℝ)^1010))
    (hu : Border.Units (P.graph.adjMatrix ℤ)) : Unpacks (T.full a P d) H := by
  have hc : Fintype.card (X ⊕ WithPaths (Cells.Site B R)) + Fintype.card W = N := by
    unfold Mount at he
    rw [Fintype.card_sum] at he
    rw [Fintype.card_sum,add_assoc,he]
  have h1 : Fintype.card (X ⊕ WithPaths (Cells.Site B R)) ≤ y^2001 :=
    (Nat.le_add_right _ _).trans (hc.le.trans g.upper)
  have hq := T.bulk_full a P d hm g.high (by exact_mod_cast hr) (by exact_mod_cast h1)
  intro Y _ _ G
  exact c.unpack (T.full a P d) n hc hn hq ((T.full_units a P d).mpr hu) G

variable {A C : Finset (Exterior n (centres k) l)}
  {H : Cells.Reader W (Tags l) R D d}

theorem prepared (T : S.Machine (Tags l) R D)
    (g : Gauge N y k) (c : Certified N y k H) (hr : Fintype.card R ≤ y)
    (hn : (N:ℝ)-n ≤ N/100000)
    (he : Fintype.card (TrialSpace n (centres k)) + Fintype.card (Mount S.B R W) = N)
    (hb : S.B < 2^d) (hf : Families n (centres k) l (reach k) A C) :
    Prepared T H C := by
  refine ⟨hb,c.disjoint,c.connected,c.occupied,?_⟩
  intro a P hp
  have hv := hf.valid P hp
  have hx : Fintype.card (TrialSpace n (centres k)) ≤ y^2001 :=
    (Nat.le_add_right _ _).trans (he.le.trans g.upper)
  have hm := Reader.bulk_input hv (by positivity) g.high (by exact_mod_cast hx)
  intro Y _ _ G
  exact certified_board T a g c hr hn he hm hv.units G

end Scheme
end ConnectedDS
