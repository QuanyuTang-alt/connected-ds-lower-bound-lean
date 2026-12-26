module

public import ConnectedDS.BankAction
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

@[expose] def hushed := mute (T.net a) (spine B R) (T.signMatrix a)

theorem hub_row (j : Fin B) (z : Solo) (x : Site B R) :
    T.hushed a (j,.inl z) x = T.net a (j,.inl z) x := by
  simp [hushed,mute,Matrix.mul_apply,spine_solo]

theorem hub_col (j : Fin B) (z : Solo) (x : Site B R) :
    T.hushed a x (j,.inl z) = T.net a x (j,.inl z) := by
  simp [hushed,mute,Matrix.mul_apply,spine_solo]

theorem hush_row (j k : Fin B) (r s : R) (p q : Label) :
    T.hushed a (j,.inr (r,p)) (k,.inr (s,q)) =
      T.cell a (j,r) (k,s) p q - (T.signed a (j,r) (k,s)/4) * (spin p * spin q) := by
  rw [hushed,mute,Matrix.sub_apply,Matrix.mul_apply,sum_eq_single_of_mem (k,s) (mem_univ _)]
  · rw [spine_mul,transpose_apply,spine_cell]
    change T.cell a (j,r) (k,s) p q - spin p / 4 * (4*T.signed a (j,r) (k,s)) *
      (delta s s * (delta k k * (spin q/4))) = _
    simp [delta];ring
  · rintro ⟨u,t⟩ _ h
    by_cases he : u = k
    · have ht : t ≠ s := fun e => h (by rw [he,e])
      simp [spine_cell,delta,ht]
    · simp [spine_cell,delta,he]

variable (b : Fin B → L)

omit [Fintype R] in
theorem cancel_block (u v : ℝ) (p : Label) (f : Label → ℝ)
    (hf : ∀ i, wave i ⬝ᵥ f = 0) :
    (∑ q, (block true u p q - u/4 * (spin p*spin q)) * f q) =
      ∑ q, (block true v p q - v/4 * (spin p*spin q)) * f q := by
  have he (q : Label) :
      (block true u p q - u/4 * (spin p*spin q)) * f q -
        (block true v p q - v/4 * (spin p*spin q)) * f q =
      ∑ i, ((amplitude u i - amplitude v i)/16 * wave i p) * (wave i q * f q) := by
    have h := block_diff u v p q
    rw [sub_eq_iff_eq_add.mp h]
    rw [show (∑ i, ((amplitude u i - amplitude v i)/16 * wave i p) * (wave i q * f q)) = (∑ i, (amplitude u i - amplitude v i)/16 *
      (wave i p * wave i q)) * f q by
        rw [sum_mul];apply sum_congr rfl;intros;ring]
    ring
  rw [← sub_eq_zero,← sum_sub_distrib]
  simp only [he]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  rw [← mul_sum]
  exact mul_eq_zero_of_right _ (hf i)

theorem hush_sector : Sector (T.hushed a) (T.bank a) T.bankMatrix := by
  refine ⟨T.bank_orth a,(T.sector a).mute_sym,?_⟩
  rw [hushed,mute,Matrix.sub_mul,(T.bank_sector a).act,Matrix.mul_assoc _ (spine B R)ᵀ,
    T.bank_perp,Matrix.mul_zero,sub_zero]

end Board

end Cells
end ConnectedDS
