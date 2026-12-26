module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

public section
open Matrix
namespace ConnectedDS
namespace QuaternionWord

abbrev Index := Fin 4
abbrev M := Matrix Index Index ℤ
abbrev Vec := Index → ℤ

/-- Left multiplication by the two norm-five integral quaternions. -/
@[expose] def letter : Bool → M
  | false => !![1,-2,0,0; 2,1,0,0; 0,0,1,-2; 0,0,2,1]
  | true  => !![1,0,-2,0; 0,1,0,2; 2,0,1,0; 0,-2,0,1]

theorem gram (a : Bool) : (letter a)ᵀ * letter a = (5 : ℤ) • (1 : M) := by
  cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide

theorem gram' (a : Bool) : letter a * (letter a)ᵀ = (5 : ℤ) • (1 : M) := by
  cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide

theorem mixed (a b : Bool) :
    let A := (letter a)ᵀ - letter b
    Aᵀ * A = (if a = b then (16 : ℤ) else 8) • (1 : M) := by
  dsimp only
  cases a <;> cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide

theorem different {a b : Bool} (h : a ≠ b) :
    let A := (letter a)ᵀ - (letter b)ᵀ
    Aᵀ * A = (8 : ℤ) • (1 : M) := by
  dsimp only
  cases a <;> cases b <;> first | contradiction | (ext i j; fin_cases i <;> fin_cases j <;> decide)

end QuaternionWord
end ConnectedDS
