module

public import ConnectedDS.NetRows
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

@[expose] def fixed (r : R) (f : Label → ℝ) : Site B R → ℝ
  | (_, .inl z) => joiner z ⬝ᵥ f
  | (j, .inr (s,p)) =>
    if T.mobile s r then block true 0 p ⬝ᵥ f else ∑ k, block false (T.const s r j k) p ⬝ᵥ f

omit [Fintype R] in
theorem fixed_static (r : R) {f : Label → ℝ} (hf : spin ⬝ᵥ f = 0) : Static (T.fixed r f) := by
  have h (b w) : spin ⬝ᵥ (fun p => block b w p ⬝ᵥ f) = 0 := by
    unfold dotProduct
    simp only [mul_sum]
    rw [sum_comm]
    have he (p q) : spin p * (block b w p q * f q) = (block b w q p * spin p) * f q := by
      rw [block_symm b w p];ring
    simp only [he,← sum_mul]
    change ∑ q, (block b w q ⬝ᵥ spin) * f q = 0
    simp only [block_spin,mul_assoc,← mul_sum]
    change 4*(w*(spin ⬝ᵥ f)) = 0
    rw [hf,mul_zero,mul_zero]

  constructor
  · intro j s
    by_cases hm : T.mobile s r = true
    · simp only [fixed,hm,ite_true];exact h _ _
    · simp only [fixed,hm,Bool.false_eq_true,ite_false]
      rw [dotProduct]
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_eq_zero (fun k _ => h false (T.const s r j k))
  · rintro j k he (z|⟨s,p⟩)
    · rfl
    · simp only [fixed]
      split
      · rfl
      · exact T.steady s r (fun w => block false w p ⬝ᵥ f)
          (by simp [dotProduct,block_absent]) _ _ (region_eq T.many he)

omit [Fintype R] in
theorem delta_block (w : ℝ) (p : Label) {f : Label → ℝ} (hf : spin ⬝ᵥ f = 0) :
    block true w p ⬝ᵥ f = block true 0 p ⬝ᵥ f +
      ∑ i, (wave i ⬝ᵥ f)/16 * ((amplitude w i - amplitude 0 i) * wave i p) := by
  apply sub_eq_iff_eq_add'.mp
  rw [← sub_dotProduct]
  have he : block true w p - block true 0 p =
      (w/4*spin p) • spin +
      ∑ i, (((amplitude w i-amplitude 0 i)/16)*wave i p) • wave i := by
    funext q
    rw [Pi.sub_apply,block_diff,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
    congr 1
    · ring
    · apply sum_congr rfl;intros; rw [Pi.smul_apply,smul_eq_mul];ring
  rw [he,add_dotProduct,smul_dotProduct,hf,smul_zero,zero_add,sum_dotProduct]
  apply sum_congr rfl;intros;rw [smul_dotProduct,smul_eq_mul];ring

end Board

end Cells
end ConnectedDS
