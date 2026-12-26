module

public import ConnectedDS.FixedLinks
public import ConnectedDS.LinkForm
public import ConnectedDS.BlockRows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Fixed
open Links QuaternionWord
variable {r : ℕ}

@[expose] def endpoint (x : Fin r × Side) : Slot r × Index :=
  Sum.elim (fun i => (before x.1,i)) (fun i => (after x.1,i)) x.2

/-- Each link between two successive symbols consists of four unit
columns. Free ends have corresponding singleton columns. -/
@[expose] def chainFixed (r : ℕ) : Matrix (Fin r × Side) (Slot r × Index) ℝ :=
  Matrix.of fun x c => if endpoint x = c then 1 else 0

theorem chain_signed (x : Fin r × Side) (c : Slot r × Index) : SignValue (chainFixed r x c) := by
  simp only [chainFixed,of_apply]
  split <;> simp [SignValue]

theorem chain_gram (x y : Fin r × Side) :
    (chainFixed r * (chainFixed r)ᵀ) x y = if endpoint x = endpoint y then 1 else 0 := by
  simp [chainFixed,Matrix.mul_apply,eq_comm]

/-- Identify the left and right coordinates of each symbol with
successive layers of the block tridiagonal chain. -/
@[expose] def unpack (x : Fin r × Side) : Fin (2*r) × Index :=
  Sum.elim (fun i => (⟨2*x.1.val,by omega⟩,i))
    (fun i => (⟨2*x.1.val+1,by omega⟩,i)) x.2

theorem unpack_injective : Function.Injective (unpack (r := r)) := by
  rintro ⟨i,x|x⟩ ⟨j,y|y⟩ h <;> simp [unpack,Fin.ext_iff] at h ⊢ <;>
    omega

@[expose] def unroll (r : ℕ) : Fin r × Side ≃ Fin (2*r) × Index :=
  Equiv.ofBijective unpack ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨unpack_injective, by simp [Index,Side]; ring⟩)

@[simp] theorem unroll_left (i : Fin r) (a : Index) :
    unroll r (i,.inl a) = (⟨2*i.val,by omega⟩,a) := rfl

@[simp] theorem unroll_right (i : Fin r) (a : Index) :
    unroll r (i,.inr a) = (⟨2*i.val+1,by omega⟩,a) := rfl

end Fixed
end ConnectedDS
