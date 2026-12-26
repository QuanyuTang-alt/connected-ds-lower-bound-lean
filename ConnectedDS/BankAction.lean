module

public import ConnectedDS.BankRows
import Mathlib.Tactic.LinearCombination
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
variable {B d : ℕ} {R K L D X W : Type}

namespace Board
variable (T : Board B R K L D) (a : Fin B → L) [Fintype R]

theorem action_left (x : Site B R) (j : Fin B) (i : Axis) :
    (T.net a * T.bank a) x (j,.inl i) = (T.bank a * T.bankMatrix) x (j,.inl i) := by
  change T.net a x ⬝ᵥ basis j (.inl i) = _
  rw [dot_basis_side]
  rcases x with ⟨k,(z|⟨t,b⟩)|⟨r,p⟩⟩
  · rw [T.bank_at_hub]
    simp [net,wire,side,road,link,hub,together]
  · rw [T.bank_at_side a k j t b]
    cases b <;> by_cases he : t = i <;>
      simp [net,wire,side,road,link,hub,together,localMatrix,he,tone,delta_symm k j]
  · rw [T.bank_at_cell,sum_eq_single_of_mem i (mem_univ _)]
    · simp only [net,Matrix.of_apply,wire,joiner,side,half_eq,localMatrix,delta_symm k j,
        tone,Bool.false_eq_true,ite_false,ite_true,show delta i i = 1 by simp [delta]]
      ring
    · intro t _ h;simp [localMatrix,delta,h]

omit [Fintype R] in
theorem cell_mode (k j : Fin B) (r s : R) (p : Label) (i : Axis) :
    T.cell a (k,r) (j,(T.perm (a j)).symm s) p ⬝ᵥ wave i =
      delta j k * wave i p * T.pattern (T.perm (a j) r) s i := by
  have hh := T.pattern_eq r ((T.perm (a j)).symm s) (a j) i
  rw [Equiv.apply_symm_apply] at hh
  rw [← hh]
  unfold cell
  dsimp only
  split
  · change (delta k j • block true _ p) ⬝ᵥ wave i = _
    rw [smul_dotProduct,block_wave,smul_eq_mul]
    by_cases h : k = j
    · simp [h,delta];ring
    · simp [delta,h,Ne.symm h]
  · rw [block_wave];simp

theorem action_right (x : Site B R) (j : Fin B) (s : R) (i : Axis) :
    (T.net a * T.bank a) x (j,.inr (s,i)) = (T.bank a * T.bankMatrix) x (j,.inr (s,i)) := by
  change T.net a x ⬝ᵥ (T.bank a).col (j,.inr (s,i)) = _
  rw [T.bank_cell,dot_basis_cell]
  rcases x with ⟨k,(z|⟨t,b⟩)|⟨r,p⟩⟩
  · rw [T.bank_at_hub]
    simp [dotProduct,net,wire,joiner,← mul_sum,wave_sum]
  · rw [T.bank_at_side a k j t b]
    change (delta k j • joiner (side t b)) ⬝ᵥ wave i / 4 = _
    rw [smul_dotProduct,joiner_wave,smul_eq_mul,delta_symm k j]
    change _ = tone b * (coeff * delta j k) * (4*coeff*delta t i)
    linear_combination -4*tone b*delta j k*delta t i*coeff_sq
  · rw [T.bank_at_cell,sum_eq_single_of_mem i (mem_univ _)]
    · change T.cell a (k,r) (j,(T.perm (a j)).symm s) p ⬝ᵥ wave i / 4 = _
      rw [T.cell_mode]
      rw [show T.localMatrix (.inr (T.perm (a j) r,i)) (.inr (s,i)) = T.pattern (T.perm (a j) r) s i by simp [localMatrix,delta]]
      ring
    · intro t _ h;simp [localMatrix,delta,h]

theorem bank_sector : Sector (T.net a) (T.bank a) T.bankMatrix := by
  refine ⟨T.bank_orth a,(T.sector a).sym,?_⟩
  ext x ⟨j,i|⟨s,i⟩⟩
  · exact T.action_left a x j i
  · exact T.action_right a x j s i

end Board

end Cells
end ConnectedDS
