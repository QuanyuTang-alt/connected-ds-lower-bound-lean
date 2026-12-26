module

public import ConnectedDS.Rectangle
public import ConnectedDS.WeightExistence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Scheme
variable {S : Scheme}

theorem g_le_L (S : Scheme) : S.g ≤ S.L :=
  Nat.pow_le_pow_left (by decide : 2 ≤ 5) _

theorem private_bound (v : Fin S.g) : 3*v.val + 4 ≤ 13*S.L := by
  have := S.g_le_L
  omega

@[expose] def pathArray (S : Scheme) (h : 1024 ≤ S.g) :
    Rectangle S.g S.d Unit Unit where
  weight v _ := 3*v.val + 4
  sign _ _ _ := 1
  signed _ _ _ := SignValue.one
  matrix v _ := Classical.choice (weights_exist h _ (private_bound v))

theorem path_form (h : 1024 ≤ S.g) (v : Fin S.g) (a b : Unit) :
    (S.pathArray h).form v a b = 3 * (v.val : ℝ) + 4 := by
  simp [Rectangle.form,pathArray]

end Scheme
end ConnectedDS
