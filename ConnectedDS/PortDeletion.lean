module

public import ConnectedDS.Adjacency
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

variable {A B : Matrix V V ℤ} {Z Y : Matrix V K ℤ} {D D' : Matrix K K ℤ}

@[expose] def tagPow (A : Matrix V V ℤ) (Z : Matrix V K ℤ) (r : ℕ) := Zᵀ * A^r * Z

@[expose] def ports (A : Matrix V V ℤ) (Z : Matrix V K ℤ) (D : Matrix K K ℤ) (r : ℕ) :=
  ((grow A Z D)^r).toBlocks₂₂

@[expose] def ladder (A : Matrix V V ℤ) (Z : Matrix V K ℤ) (D : Matrix K K ℤ)
    (a b : ℕ) := Zᵀ * A^a * ((grow A Z D)^b).toBlocks₁₂

theorem block_right (M : Matrix (V ⊕ K) (V ⊕ K) ℤ) :
    (grow A Z D * M).toBlocks₁₂ = A * M.toBlocks₁₂ + Z * M.toBlocks₂₂ ∧
    (grow A Z D * M).toBlocks₂₂ = Zᵀ * M.toBlocks₁₂ + D * M.toBlocks₂₂ := by
  rw [← fromBlocks_toBlocks M]
  simp [grow,fromBlocks_multiply]

theorem ladder_zero (A : Matrix V V ℤ) (Z : Matrix V K ℤ) (D : Matrix K K ℤ) (b : ℕ) :
    ladder A Z D 0 b = ports A Z D (b+1) - D * ports A Z D b := by
  rw [ladder,pow_zero,Matrix.mul_one,ports,ports,pow_succ',
    (block_right _).2,add_sub_cancel_right]

theorem ladder_one (A : Matrix V V ℤ) (Z : Matrix V K ℤ) (D : Matrix K K ℤ) (a : ℕ) :
    ladder A Z D a 1 = tagPow A Z a := by
  rw [ladder,pow_one]
  rfl

theorem step (A : Matrix V V ℤ) (Z : Matrix V K ℤ) (D : Matrix K K ℤ) (a b : ℕ) :
    ladder A Z D (a+1) b = ladder A Z D a (b+1) - ladder A Z D a 1 * ports A Z D b := by
  rw [ladder_one,ladder,ladder,tagPow,ports,pow_succ A,pow_succ',
    (block_right _).1,Matrix.mul_add,← Matrix.mul_assoc _ Z,add_sub_cancel_right]
  simp only [Matrix.mul_assoc]

theorem deletion {d : ℕ} (h : ∀ r, r ≤ d+2 → ports A Z D r = ports B Y D' r) :
    D = D' ∧ ∀ r, r ≤ d → tagPow A Z r = tagPow B Y r := by
  have he := h 1 (by omega)
  rw [ports,ports,pow_one,pow_one] at he
  change D = D' at he
  subst D'
  refine ⟨rfl,?_⟩
  have hp (a b : ℕ) (ha : a+b ≤ d+1) : ladder A Z D a b = ladder B Y D a b := by
    induction a generalizing b with
    | zero => rw [ladder_zero,ladder_zero,h b (by omega),h (b+1) (by omega)]
    | succ a ih => rw [step,step,ih (b+1) (by omega),ih 1 (by omega),h b (by omega)]
  intro r hr
  rw [← ladder_one A Z D,← ladder_one B Y D]
  exact hp r 1 (by omega)

end Arms

end Reader
end ConnectedDS
