module

public import ConnectedDS.Resample
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Chance
variable {D : Type} [Fintype D] [Nonempty D]
  {R : ℝ} {j m n : ℕ} {a b : Prop}

@[expose] def credit (R : ℝ) (j : ℕ) (a : Prop) (n : ℕ) :=
  if a ∧ j ≤ n then R^(n-j) else 0

theorem credit_nonneg (hr : 0 ≤ R) (j : ℕ) (a : Prop) (n : ℕ) : 0 ≤ credit R j a n := by
  unfold credit
  split <;> positivity

theorem credit_step (hr : 4 ≤ R) (hb : b → a) (hu : m ≤ n+1) :
    credit R j b m ≤ flag (b ∧ j ≤ m) + credit R j a n *
      (1/R + R * flag (n ≤ m)) := by
  have hr' : 1 ≤ R := by linarith
  have hp : 0 < R := by linarith
  have hz : 0 ≤ credit R j a n * (1/R + R * flag (n ≤ m)) :=
    mul_nonneg (credit_nonneg hp.le _ _ _) (by unfold flag;split <;> positivity)
  by_cases h : b ∧ j ≤ m
  · rw [credit,ite_eq_left h,flag,ite_eq_left h]
    by_cases he : m = j
    · rw [he] at hz
      rw [he,Nat.sub_self,pow_zero]
      exact le_add_of_nonneg_right hz
    have hn : j ≤ n := by omega
    rw [credit,ite_eq_left (And.intro (hb h.1) hn)]
    by_cases hh : n ≤ m
    · rw [flag,ite_eq_left hh,mul_one]
      apply le_trans _ (le_add_of_nonneg_left zero_le_one)
      calc
        _ ≤ R^(n-j+1) := pow_le_pow_right₀ hr' (by omega)
        _ = _ * R := pow_succ _ _
        _ ≤ _ := by gcongr;exact le_add_of_nonneg_left (by positivity)
    · rw [flag,ite_eq_right hh,mul_zero,add_zero]
      apply le_trans _ (le_add_of_nonneg_left zero_le_one)
      rw [← mul_div_assoc,mul_one,le_div_iff₀ hp,← pow_succ]
      exact pow_le_pow_right₀ hr' (by omega)
  · rw [credit,ite_eq_right h,flag,ite_eq_right h,zero_add]
    exact hz

theorem credit_mean (hr : 4 ≤ R) (j n : ℕ) (a : Prop) (b : D → Prop) (m : D → ℕ)
    (hb : ∀ d, b d → a) (hu : ∀ d, m d ≤ n+1)
    (hf : a → j ≤ n → prob (fun d => n ≤ m d) ≤ 1 / R^2) :
    mean (fun d => credit R j (b d) (m d)) ≤
    prob (fun d => b d ∧ j ≤ m d) + (2/R) * credit R j a n := by
  apply (mean_mono (fun d => credit_step (j := j) hr (hb d) (hu d))).trans
  rw [mean_add,mean_mul,mean_add,mean_const,mean_mul]
  unfold prob
  apply add_le_add le_rfl
  by_cases h : a ∧ j ≤ n
  · have hh := hf h.1 h.2
    unfold prob at hh
    rw [mul_comm (2/R)]
    apply mul_le_mul_of_nonneg_left _ (credit_nonneg (by linarith) _ _ _)
    have hp : 0 < R := by linarith
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh hp.le)).trans_eq (by field_simp;ring)
  · rw [credit,ite_eq_right h,zero_mul,mul_zero]

end Chance
end ConnectedDS
