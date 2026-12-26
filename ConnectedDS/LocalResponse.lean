module

public import ConnectedDS.PortLocal
public import ConnectedDS.LayoutOutput
public import ConnectedDS.Machine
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

open Rectangle Links QuaternionWord
variable {I : Type}

open PathPoly
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 95000
variable [DecidableEq K]

theorem designP_out (h : 1024 ≤ S.g) (hb : 2 ≤ S.B)
    (i : I) (o : Option K) (cut : Bool)
    (a : Fin S.B → Letters I S.d S.g) (hn : 2 ≤ S.n) :
    (S.designP h hb i o cut).layout.Excites a
      (fun t => ev t (pathFactor (Word.rows (fun j => a j i)) cut * pathPad S.n cut))
      (fun t k => S.pathGain h (fun j => a j i) cut t * ind (o = some k)) := by
  have hh := @Layout.Rect.excites S.B S.d S.g I S.PathSlot S.PCols K inferInstance inferInstance
    S.PathRows S.PathCols inferInstance inferInstance inferInstance (Classical.typeDecidableEq S.PathCols)
    (S.designP h hb i o cut) a S.rowP S.colP inferInstance inferInstance inferInstance
    (S.pathRect h (fun j => a j i) cut) (start S.steps cut) o _ _
    (pathProfile h (fun j => a j i) cut hn) (entryP_eq h i cut a) (portP_eq hb o cut)
  unfold pathGain
  exact hh

theorem designQ_out (h : 1024 ≤ S.g) (hb : 2 ≤ S.B)
    (i : I) (k : K) (ν : Index)
    (a : Fin S.B → Letters I S.d S.g) (hr : 0 < S.r) :
    (S.designQ h hb i k ν).layout.Excites a
      (fun t => ev t (Q S.j S.r ^ 4 * U^(24*S.r)))
      (fun t l => S.chainGain h (fun j => a j i) ν t * ind (some k = some l)) := by
  have hh := @Layout.Rect.excites S.B S.d S.g I S.QSlot S.QCols K inferInstance inferInstance
    S.ChainRows S.ChainCols inferInstance inferInstance inferInstance
    (@instDecidableEqSum _ _ (Classical.typeDecidableEq (Fin S.B × Rectangle.Cols S.d (2^S.j) LinkCol)) inferInstance)
    (S.designQ h hb i k ν) a S.rowQ S.colQ inferInstance inferInstance inferInstance
    (S.chainRect h (fun j => a j i)) (S.ends (fun j => a j i) ν) (some k) _ _
    (chainProfile h (fun j => a j i) ν hr) (entryQ_eq h i a)
    (fun x => portQ_eq hb k ν x (fun j => a j i))
  unfold chainGain
  exact hh

end Scheme
end ConnectedDS
