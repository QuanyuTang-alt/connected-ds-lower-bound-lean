module

public import ConnectedDS.ArmMatrix
public import ConnectedDS.CompleteSlots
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

variable {A B : Matrix V V ℤ} {Z Y : Matrix V K ℤ}

abbrev pinD (V : Type) (i : K) : Wing V K := .inr (.inl (.inl (.inl i)))
abbrev pinB (V : Type) (i : K) : Wing V K := .inr (.inl (.inl (.inr i)))
abbrev pinA (V : Type) (i : K) : Wing V K := .inr (.inl (.inr i))
abbrev pinU (V : Type) (i : K) : Wing V K := .inr (.inr (.inl i))
abbrev pinR (V : Type) (i : K) : Wing V K := .inr (.inr (.inr i))

variable (A Z)

theorem start_col (i : K) (t : Wing V K) :
    start V K t i = point (pinA V i) t + point (pinU V i) t := by
  rcases t with t|(((t|t)|t)|(t|t)) <;>
    simp [start,stack,Matrix.one_apply,point,Pi.single_apply,pinA,pinU,eq_comm]

theorem colB (i : K) (t : Wing V K) : arm A Z t (pinB V i) = point (pinA V i) t + point (pinD V i) t := by
  rcases t with t|(((t|t)|t)|(t|t)) <;>
    simp [arm,grow,tipCols,headCols,tips,path,edge,Matrix.one_apply,point,Pi.single_apply,
      pinB,pinA,pinD,eq_comm]

theorem colA (i : K) (t : Wing V K) : arm A Z t (pinA V i) = point (pinB V i) t := by
  rcases t with t|(((t|t)|t)|(t|t)) <;>
    simp [arm,grow,tipCols,headCols,tips,path,edge,Matrix.one_apply,point,Pi.single_apply,
      pinA,pinB,eq_comm]

theorem colU (i : K) (t : Wing V K) : arm A Z t (pinU V i) = point (pinR V i) t := by
  rcases t with t|(((t|t)|t)|(t|t)) <;>
    simp [arm,grow,tipCols,headCols,tips,path,edge,Matrix.one_apply,point,Pi.single_apply,
      pinU,pinR,eq_comm]

theorem colR (i : K) (t : Wing V K) : arm A Z t (pinR V i) = point (pinU V i) t := by
  rcases t with t|(((t|t)|t)|(t|t)) <;>
    simp [arm,grow,tipCols,headCols,tips,path,edge,Matrix.one_apply,point,Pi.single_apply,
      pinR,pinU,eq_comm]

theorem point_pull (e : W ≃ V) (i j : W) : point (e i) (e j) = point i j := by
  simp [point,Pi.single_apply]

end Arms

end Reader
end ConnectedDS
