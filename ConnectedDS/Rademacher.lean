module

public import ConnectedDS.Resample
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Real
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Concentration
open Chance
variable {I : Type} [Fintype I] [DecidableEq I] {n L : ℕ}

theorem exp_pair (x : ℝ) : (exp x + exp (-x))/2 ≤ exp (x^2) := by
  have h (z : ℝ) : exp z ≤ exp (z^2)/(z^2-z+1) := by
    have hp : 0 < z^2-z+1 := by nlinarith [sq_nonneg (z-1/2)]
    rw [le_div_iff₀ hp]
    exact (mul_le_mul_of_nonneg_left (add_one_le_exp (z^2-z)) (exp_pos _).le).trans_eq
      (by rw [← exp_add,add_sub_cancel])
  have hp : 0 < x^2-x+1 := by nlinarith [sq_nonneg (x-1/2)]
  have hn : 0 < x^2+x+1 := by nlinarith [sq_nonneg (x+1/2)]
  have hh := h (-x)
  rw [neg_sq,sub_neg_eq_add] at hh
  apply (div_le_div_of_nonneg_right (add_le_add (h x) hh) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),div_add_div _ _ hp.ne' hn.ne',
    div_le_iff₀ (mul_pos hp hn)]
  nlinarith [mul_nonneg (exp_pos (x^2)).le (show 0 ≤ x^4 by positivity)]

@[expose] def sign (b : Bool) : ℝ := if b then 1 else -1

theorem mean_pair (x : ℝ) : mean (fun y => exp (sign y*x)) ≤ exp (x^2) := by
  simpa [mean,Fintype.sum_bool,sign,add_comm] using exp_pair x

theorem mgf (w : I → ℝ) (S : Finset I) :
    mean (fun y : I → Bool => exp (∑ i ∈ S, sign (y i)*w i)) ≤ exp (∑ i ∈ S, w i^2) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    let f (y : I → Bool) := exp (∑ j ∈ insert i S, sign (y j)*w j)
    have he (y : I → Bool) : mean (fun z => f (Function.update y i z)) ≤
        exp (w i^2) * exp (∑ j ∈ S, sign (y j)*w j) := by
      have h (z : Bool) : f (Function.update y i z) =
          exp (∑ j ∈ S, sign (y j)*w j) * exp (sign z*w i) := by
        unfold f
        rw [sum_insert hi,Function.update_self,exp_add,mul_comm]
        congr 2
        exact sum_congr rfl fun j hj => by
          rw [Function.update_of_ne (show j ≠ i from by rintro rfl;contradiction)]
      simp_rw [h]
      rw [mean_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (mean_pair _) (exp_pos _).le
    change mean f ≤ _
    rw [mean_update i f,sum_insert hi,exp_add]
    apply (mean_mono he).trans
    rw [mean_mul]
    exact mul_le_mul_of_nonneg_left ih (exp_pos _).le

theorem sign_tail (w : I → ℝ) (hw : ∑ i, w i ^ 2 ≤ 1) (b : ℝ)
    (hb : 0 ≤ b) (hn : (n:ℝ) ≤ b^2) :
    Rare (fun y : I → Bool => 2*b ≤ ∑ i, sign (y i)*w i) n := by
  let P (y : I → Bool) := 2*b ≤ ∑ i, sign (y i)*w i
  have hh (y : I → Bool) : exp (2*b^2) * flag (P y) ≤ exp (∑ i, sign (y i)*(b*w i)) := by
    unfold flag
    split
    · rename_i h
      rw [mul_one,exp_le_exp]
      apply le_trans _ (show b * (∑ i, sign (y i)*w i) = _ from by
        rw [mul_sum];exact sum_congr rfl fun i _ => by ring).le
      exact (show 2*b^2 = b*(2*b) by ring).le.trans (mul_le_mul_of_nonneg_left h hb)
    · rw [mul_zero];exact (exp_pos _).le
  have h := (mean_mono hh).trans (mgf (fun i => b*w i) univ)
  simp only [mean_mul,mul_pow,← mul_sum] at h
  have ht : exp (b^2)*exp (b^2)*prob P ≤ exp (b^2) := by
    rw [← exp_add,← two_mul]
    exact h.trans (exp_le_exp.mpr (mul_le_of_le_one_right (sq_nonneg _) hw))
  rw [mul_assoc] at ht
  have hl : (2:ℝ)^n ≤ exp (b^2) := by
    apply le_trans _ (exp_le_exp.mpr hn)
    rw [← mul_one (n:ℝ),exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _
  change prob P * 2^n ≤ 1
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right hl (prob_nonneg _)).trans
    (le_of_mul_le_mul_left (ht.trans_eq (mul_one _).symm) (exp_pos _))

end Concentration
end ConnectedDS
