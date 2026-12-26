module

public import ConnectedDS.Excitation
public import ConnectedDS.LocalResponse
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

open PathPoly QuaternionWord Multiplex
variable [Fintype K] [DecidableEq K]
set_option linter.unusedSectionVars false

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 155000

theorem path_out (h : 1024 ≤ S.g) (hb : 2 ≤ S.B) (a : S.Tape K) (e : Replica K) :
    (S.devicesP h hb e).Excites a (S.pathProd a e) (S.pathResp h a e) :=
  designP_out h hb e.1.1 (exposeMark e) e.1.2 a (scales h hb).1

theorem chain_out (h : 1024 ≤ S.g) (hb : 2 ≤ S.B) (ν : Index) (a : S.Tape K) (k : K) :
    (S.devicesQ h hb ν k).Excites a (S.chainProd k) (S.chainResp h ν a k) :=
  designQ_out h hb (k,true) k ν a (scales h hb).2

theorem path_batch (h : 1024 ≤ S.g) (hb : 2 ≤ S.B) (a : S.Tape K) :
    (Layout.repeatOn (S.devicesP h hb)).Excites a (∏ e, S.pathProd a e) (∑ e, S.pathResp h a e) :=
  Layout.Excites.repeatOn (path_out h hb a)

theorem chain_batch (h : 1024 ≤ S.g) (hb : 2 ≤ S.B) (ν : Index) (a : S.Tape K) :
    (Layout.repeatOn (S.devicesQ h hb ν)).Excites a (∏ k : K, S.chainProd k)
      (∑ k, S.chainResp h ν a k) :=
  Layout.Excites.repeatOn (chain_out h hb ν a)

theorem apparatus_out (h : 1024 ≤ S.g) (hb : 2 ≤ S.B) (ν : Index) (a : S.Tape K) :
    (S.apparatus K h hb ν).Excites a (S.prodFun a) (S.gainFun h ν a) := by
  exact Layout.Excites.both (path_batch h hb a) (chain_batch h hb ν a)

@[expose] def engine (S : Scheme) (K : Type) [Fintype K]
    (h : 1024 ≤ S.g) (hb : 2 ≤ S.B) (V : S.Values) : S.Machine K (S.Roles K) (S.Keys K) :=
  (S.apparatus K h hb V.coord).board hb

theorem engine_encodes (K : Type) [Fintype K] [DecidableEq K]
    (h : 1024 ≤ S.g) (hb : 2 ≤ S.B) (V : S.Values) :
    Encodes (S.engine K h hb V) V :=
  encodes_of_excites h hb (scales h hb).1 (scales h hb).2 V (S.apparatus K h hb V.coord)
    (apparatus_out h hb V.coord)

end Scheme
end ConnectedDS
