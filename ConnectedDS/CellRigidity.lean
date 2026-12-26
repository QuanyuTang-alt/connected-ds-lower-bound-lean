module

public import ConnectedDS.CellPin
public import ConnectedDS.CellAction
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

theorem Binary.spin_norm {f : Label → ℝ} (h : ∀ p, Binary (f p)) :
    |f ⬝ᵥ spin| ≤ 8 := by
  have he : 2 * (f ⬝ᵥ spin) = ∑ p, (2*f p - 1)*spin p := by
    simp only [sub_mul,one_mul,sum_sub_distrib,spin_sum,sub_zero,mul_assoc,← mul_sum,dotProduct]
  have hh := abs_sum_le_sum_abs (fun p => (2*f p - 1)*spin p) univ
  rw [← he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  have hv : ∀ p, |(2*f p - 1)*spin p| = 1 := by
    intro p
    rcases h p with h'|h' <;> rcases spin_cases p with he|he <;> norm_num [he,h']
  simp only [hv,sum_const,card_univ,label_count,nsmul_eq_mul,Nat.cast_ofNat] at hh
  linarith

@[expose] def perp (f : Label → ℝ) := f - ((spin ⬝ᵥ f) / 16) • spin

theorem perp_spin (f : Label → ℝ) : spin ⬝ᵥ perp f = 0 := by
  rw [perp,dotProduct_sub,dotProduct_smul,spin_dot,smul_eq_mul]
  ring

theorem agree_perp {x y : Label → ℝ}
    (h : ∀ f, spin ⬝ᵥ f = 0 → x ⬝ᵥ f = y ⬝ᵥ f) (p : Label) :
    16 * (x p - y p) = ((x ⬝ᵥ spin) - (y ⬝ᵥ spin)) * spin p := by
  have ht := h _ (perp_spin (delta p))
  simp only [perp,dotProduct_sub,dotProduct_smul,smul_eq_mul,dotProduct_comm _ (delta p),
    delta_dot] at ht
  linarith

theorem rigid {x y : Label → ℝ}
    (hx : ∀ p, Binary (x p)) (hy : ∀ p, Binary (y p))
    (hb : |y ⬝ᵥ spin| < 8)
    (h : ∀ f, spin ⬝ᵥ f = 0 → x ⬝ᵥ f = y ⬝ᵥ f) : x = y := by
  funext p
  by_contra hn
  have he := congrArg abs (agree_perp h p)
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<16),
    (hx p).sub_abs (hy p) hn] at he
  have hp : |spin p| = 1 := by rcases spin_cases p with h'|h' <;> norm_num [h']
  rw [hp,mul_one,mul_one] at he
  linarith [Binary.spin_norm hx,abs_sub (x ⬝ᵥ spin) (y ⬝ᵥ spin)]

end Cells
end ConnectedDS
