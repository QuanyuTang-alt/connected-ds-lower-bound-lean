module

public import ConnectedDS.PermMoves
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Cells

variable {B d g : ℕ} {I R C K : Type}

namespace Link

open Rectangle
variable (A : Rectangle g d R C) (i : I)
  (u : Fin (d*g)) (r : R) (c : Cols d g C)

@[expose] def entry : Link B I d g :=
  move i (pos u).1 (pos u).2 c.1
    (A.sign c.1 r c.2.1 * (A.matrix c.1 c.2.1).mat (pos u).1 c.2.2)
    ((A.signed _ _ _).mul ((A.matrix _ _).signed _ _))

theorem entry_mode (l : Letters I d g) (t : Axis) :
    (entry (B := B) A i u r c).mode l t =
      (entry (B := B) A i (placePerm i l u) r c).mode baseLetter t := by
  by_cases h : l i (pos u).1 (pos u).2 = c.1 <;> simp [entry,mode,move,pos_perm,baseLetter,h]

theorem entry_at (a : Fin B → Letters I d g) (j k : Fin B) :
    (entry A i u r c).atAddr a j k =
      if j = k then A.block (fun j => a j i) j (pos u,r) c else 0 := by
  by_cases h : j = k <;> simp [entry,atAddr,move,Rectangle.block,delta,h]

end Link

end Cells
end ConnectedDS
