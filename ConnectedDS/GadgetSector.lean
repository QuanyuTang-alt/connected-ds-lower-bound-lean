module

public import ConnectedDS.Island
public import ConnectedDS.TierShift
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Filter
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Cells
variable {B d : ℕ} {R K L D : Type} {a b : Fin B → L}
  {T : Board B R K L D} {u : Mirror (Fin B) (Fin B)}

set_option linter.unusedSectionVars false
open Pads
variable {W : Type}
abbrev Mount (B : ℕ) (R W : Type) := WithPaths (Site B R) ⊕ W
abbrev Reader (W K R D : Type) (d : ℕ) := Marked W (K ⊕ Extra R D d)
namespace Board
variable (T : Board B R K L D) (a : Fin B → L) (H : Reader W K R D d)

@[expose] def gadget : Marked (Mount B R W) K :=
  plug (grow (T.core a)) (shifted (T.aux a d)) H

theorem gadget_disjoint (hh : H.DisjointMarks) : (T.gadget a H).DisjointMarks :=
  plug_disjoint _ _ _ (T.ports a) hh

theorem gadget_connected (hc : H.graph.Connected) (hh : ∀ k, (H.sets k).Nonempty) :
    (T.gadget a H).graph.Connected :=
  plug_connected _ _ _ hc hh (tier_cover _)

theorem gadget_occupied (hh : ∀ k, (H.sets k).Nonempty) :
    ∀ k, ((T.gadget a H).sets k).Nonempty :=
  plug_nonempty _ _ _ hh

@[expose] def gadget_iso {X : Type} (P : Marked X K) :
    P.attach (T.gadget a H) ≃g (T.full a P d).attach H := plug_iso _ _ _ _

@[expose] def axisMap (B : ℕ) (R W : Type) := widen W (trip (spine B R))
@[expose] def component := withPaths (T.signMatrix a)
@[expose] def probes := tripleZero (((4:ℝ)⁻¹) • T.leads)
variable [Fintype R] [Fintype W]

theorem probes_eq :
    (axisMap B R W)ᵀ * (T.gadget a H).cols = T.probes := by
  rw [gadget,plug_cols,axisMap,island_top,grow_cols,trip_T,trip_zero,T.spine_ports]
  rfl

variable [Fintype D]
theorem gadget_adj (hh : H.DisjointMarks) :
    (T.gadget a H).adj = island (withPaths (T.net a)) (T.extras a d).cols H.adj (back H).cols := by
  rw [gadget,plug_adj _ _ _ hh,grow_adj,T.core_adj]
  rfl

theorem gadget_sector (hh : H.DisjointMarks) :
    Sector (T.gadget a H).adj (axisMap B R W) (T.component a) := by
  rw [T.gadget_adj a H hh]
  exact (T.sector a).triplet.island (T.extra_off a) (symm_realAdj H.graph) _

end Board

open Board
variable [Fintype R] [Fintype W] [Fintype D] {H : Reader W K R D d}

@[expose] def liftMover (T : Board B R K L D) (a b : Fin B → L)
    (u : Mirror (Fin B) (Fin B)) (W : Type) :=
  extendTurn W (trip (T.mover a b u))

theorem Aligned.turn (h : Aligned T d a b u) (hh : H.DisjointMarks) :
    Turn (mute (T.gadget a H).adj (axisMap B R W) (T.component a))
      (mute (T.gadget b H).adj (axisMap B R W) (T.component b)) (liftMover T a b u W) := by
  rw [T.gadget_adj a H hh,T.gadget_adj b H hh,axisMap,island_mute,island_mute]
  exact (trip_turn (T.mover_turn a b u) (T.mover_spine a b u)).island h.move_extra _ _

theorem Aligned.turn_cols (h : Aligned T d a b u) (H : Reader W K R D d) :
    liftMover T a b u W * project (axisMap B R W) (T.gadget a H).cols =
    project (axisMap B R W) (T.gadget b H).cols := by
  have he : liftMover T a b u W * axisMap B R W = axisMap B R W := by
    rw [liftMover,axisMap,widen,extend_rows,trip_mul,T.mover_spine]
  rw [project,project,T.probes_eq,T.probes_eq,Matrix.mul_sub,← Matrix.mul_assoc,he]
  rw [gadget,gadget,plug_cols,plug_cols,liftMover,extend_rows,grow_cols,grow_cols,
    trip_zero,h.move_contacts]

end Cells
end ConnectedDS
