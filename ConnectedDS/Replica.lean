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
variable [DecidableEq K]

open Multiplex
variable [Fintype K]

abbrev Track (K : Type) := (K × Bool) × Bool
abbrev Replica (K : Type) [Fintype K] := Σ i : Track K, Fin (copies (Fintype.card K) i)

abbrev Roles (S : Scheme) (K : Type) [Fintype K] :=
  (Replica K × S.PRole) ⊕ (K × S.QRole)
abbrev Keys (S : Scheme) (K : Type) := Flags (K × Bool) S.d S.g

@[expose] def exposeMark (e : Replica K) : Option K :=
  if e.1.1.2 = false ∧ e.2.val = 0 then some e.1.1.1 else none

@[expose] def devicesP (S : Scheme) (h : 1024 ≤ S.g) (hb : 2 ≤ S.B) (e : Replica K) :=
  (S.designP h hb e.1.1 (exposeMark e) e.1.2).layout

@[expose] def devicesQ (S : Scheme) (h : 1024 ≤ S.g) (hb : 2 ≤ S.B) (ν : Index) (k : K) :=
  (S.designQ h hb (k,true) k ν).layout

@[expose] def apparatus (S : Scheme) (K : Type) [Fintype K]
    (h : 1024 ≤ S.g) (hb : 2 ≤ S.B) (ν : Index) :
    Layout S.B S.d S.g (K × Bool) K (S.Roles K) :=
  (Layout.repeatOn (S.devicesP h hb)).both (Layout.repeatOn (S.devicesQ h hb ν))

end Scheme
end ConnectedDS
