module

public import ConnectedDS.CellBlock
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

theorem block_dot (a w p) (f : Label → ℝ) :
    block a w p ⬝ᵥ f = base a w * (∑ q, f q) + w/4 * (
      spin p * (spin ⬝ᵥ f) + first a p * (first a ⬝ᵥ f) +
      second a p * (second a ⬝ᵥ f) - third a p * (third a ⬝ᵥ f)) +
      zeroAmp a w * (wave 3 p * (wave 3 ⬝ᵥ f)) := by
  simp only [dotProduct,block,Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intros; ring

theorem block_sum (a w p) : ∑ q, block a w p q = 16 * base a w := by
  have h := block_dot a w p (fun _ => 1)
  cases a <;> simp only [dotProduct,mul_one,first,second,third,Bool.false_eq_true,
    ite_false,ite_true,aux_sum.1,aux_sum.2.1,aux_sum.2.2,spin_sum,wave_sum,
    sum_const,card_univ,label_count,nsmul_eq_mul,Nat.cast_ofNat] at h <;> rw [h] <;> ring

theorem block_spin (a w p) : block a w p ⬝ᵥ spin = 4*w*spin p := by
  rw [block_dot]
  cases a <;> simp only [first,second,third,Bool.false_eq_true,ite_false,ite_true,spin_sum,
    spin_dot,aux_spin.1,aux_spin.2.1,aux_spin.2.2,wave_spin] <;> ring

@[expose] def amplitude (w : ℝ) : Axis → ℝ
  | 0 => 4*w
  | 1 => 4*w
  | 2 => -4*w
  | 3 => 16*zeroAmp true w

theorem block_wave (a w p i) : block a w p ⬝ᵥ wave i =
    if a then amplitude w i * wave i p else 0 := by
  rw [block_dot,dotProduct_comm spin,wave_spin,wave_sum]
  cases a
  · simp only [first,second,third,Bool.false_eq_true,ite_false,
      (wave_aux i).1,(wave_aux i).2.1,(wave_aux i).2.2]
    simp [zeroAmp]
  · simp only [first,second,third,ite_true,wave_dot]
    fin_cases i <;> norm_num [amplitude] <;> ring

theorem block_bound (a : Bool) {w : ℝ} (hw : SignValue w) (p : Label) :
    |block a w p ⬝ᵥ spin| ≤ 4 := by
  rw [block_spin]
  rcases spin_cases p with hs|hs <;> rcases hw with rfl|rfl|rfl <;> norm_num [hs]

theorem block_diff (u v : ℝ) (p q : Label) :
    block true u p q - block true v p q = (u-v)/4 * (spin p * spin q) +
    ∑ i, ((amplitude u i - amplitude v i)/16) * (wave i p * wave i q) := by
  simp [block,first,second,third,amplitude,base,Fin.sum_univ_succ]
  ring

end Cells
end ConnectedDS
