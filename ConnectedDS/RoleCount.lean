module

public import ConnectedDS.Replica
public import ConnectedDS.InkNumber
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

set_option synthInstance.maxSize 1024

theorem pRole_card (S : Scheme) : Fintype.card S.PRole = 8*(S.q+1) := by
  simp [PRole,PCols,PrivateCol,PathSlot,Rectangle.Cols,Fixed.Slot,q]
  ring

theorem qRole_card (S : Scheme) : Fintype.card S.QRole = 40*S.q := by
  simp [QRole,QCols,QSlot,Links.Side,Links.LinkCol,Links.Edge,Rectangle.Cols,Fixed.Slot,
    Index,q,g]
  ring

theorem role_card (S : Scheme) :
    Fintype.card (S.Roles K) =
      Fintype.card (Replica K) * (8*(S.q+1)) + Fintype.card K * (40*S.q) := by
  unfold Roles
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,pRole_card,qRole_card]

theorem keys_card (S : Scheme) :
    Fintype.card (S.Keys K) = 2 + 2 * Fintype.card K * S.q * S.g := by
  simp [Keys,Flags,q];ring

theorem site_card (B : ℕ) (R : Type) [Fintype R] :
    Fintype.card (Site B R) = B*(11+16*Fintype.card R) := by
  simp [Site,Node,Solo,Axis,mul_comm]

theorem code_card (R D : Type) [Fintype R] [Fintype D] (d : ℕ) :
    let r := Fintype.card R
    let c := Fintype.card D
    Fintype.card (Code R D d) =
      4*(11+r) + 4*(11+r)*d + 768*r + 4*c + 4*c*r + 2*c^2 := by
  simp [Code,Kind,Solo,Axis,Zone,Mode]
  ring

@[expose] def volume (K : Type) [Fintype K] :=
  1000*(1 + Fintype.card (Replica K) + Fintype.card K)

theorem roles_le (S : Scheme) : Fintype.card (S.Roles K) ≤ volume K * S.q := by
  rw [role_card]
  unfold volume
  have hq : S.q + 1 ≤ 2*S.q := by have := S.q_pos;omega
  calc
    _ ≤ Fintype.card (Replica K) * (8*(2*S.q)) + Fintype.card K * (40*S.q) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq)) _
    _ ≤ _ := by nlinarith [Nat.zero_le (Fintype.card (Replica K) * S.q),
        Nat.zero_le (Fintype.card K * S.q)]

theorem keys_le (S : Scheme) : Fintype.card (S.Keys K) ≤ volume K * S.q^2 := by
  rw [keys_card]
  have hg : S.g ≤ S.q := Nat.le_mul_of_pos_right S.g S.d_pos
  have hq : 1 ≤ S.q^2 := Nat.one_le_pow _ _ S.q_pos
  unfold volume
  calc
    _ ≤ 2 + 2 * Fintype.card K * S.q * S.q := Nat.add_le_add_left (Nat.mul_le_mul_left _ hg) _
    _ ≤ _ := by nlinarith [Nat.zero_le (Fintype.card (Replica K) * S.q^2),
        Nat.zero_le (Fintype.card K * S.q^2)]

end Scheme
end ConnectedDS
