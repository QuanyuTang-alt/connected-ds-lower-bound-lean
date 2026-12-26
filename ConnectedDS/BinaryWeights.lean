module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

@[expose] def Bit (a : ℤ) : Prop := a = 0 ∨ a = 1
@[expose] def Binary {I J : Type} (A : Matrix I J ℤ) := ∀ i j, Bit (A i j)

theorem binary_zero {I J : Type} : Binary (0 : Matrix I J ℤ) := fun _ _ => Or.inl rfl
theorem binary_one {I : Type} [DecidableEq I] : Binary (1 : Matrix I I ℤ) := by
  intro i j
  rw [Matrix.one_apply]
  split <;> simp [Bit]

theorem Binary.transpose {I J : Type} {A : Matrix I J ℤ} (h : Binary A) : Binary Aᵀ :=
  fun i j => h j i

namespace BinaryWeights
variable {I : Type} [Fintype I] [DecidableEq I]

/-- A single impulse at p produces all the signed bit weights. -/
structure System (b : ℕ) (I : Type) [Fintype I] [DecidableEq I] where
  mat : Matrix I I ℤ
  binary : Binary mat
  unit : mat.det = 1
  p : I
  r : I → ℤ
  action : mat *ᵥ r = Pi.single p 1
  w : I → ℤ
  bits : ∀ i, Bit (w i)
  high : w ⬝ᵥ r = 2^b
  cover : ∀ x : ℤ, |x| < 2^b → ∃ d : I → ℤ, (∀ i, Bit (d i)) ∧ d ⬝ᵥ r = x

@[expose] def seed : System 0 Unit where
  mat := 1
  binary := binary_one
  unit := det_one
  p := ()
  r := Pi.single () 1
  action := one_mulVec _
  w := fun _ => 1
  bits := fun _ => Or.inr rfl
  high := by simp
  cover := by
    intro x hx
    rw [pow_zero,abs_lt] at hx
    exact ⟨0,fun i => Or.inl rfl,by rw [zero_dotProduct];omega⟩

@[expose] def stage : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1,0,0; 1,1,0; 1,0,1]

@[expose] def below (w : I → ℤ) : Matrix (Fin 3) I ℤ :=
  Matrix.of fun j i => if j = 0 then w i else 0

@[expose] def suffix (t : ℤ) : Fin 3 → ℤ := ![-t,t,t]

theorem stage_unit : stage.det = 1 := by norm_num [stage,det_fin_three]
theorem stage_bits : Binary stage := by intro i j; fin_cases i <;> fin_cases j <;> simp [Bit,stage]

omit [DecidableEq I] in
theorem suffix_action (w r : I → ℤ) :
    below w *ᵥ r + stage *ᵥ suffix (w ⬝ᵥ r) = 0 := by
  funext i
  fin_cases i <;> simp [mulVec,stage,below,suffix,dotProduct]

end BinaryWeights
end ConnectedDS
