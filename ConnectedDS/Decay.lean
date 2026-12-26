module

public import ConnectedDS.FieldTrial
public import ConnectedDS.LayerBudget
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Module
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Input
open Chance Walks Krylov
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] {r l : ℕ}
  {G : SimpleGraph I} {σ τ : Toss I r} {t : F} {x : Vertex I r → F}

@[expose] def remain (k m : ℕ) : ℝ := if 0 < m then rate k ^ m else 0

variable {k m n b d : ℕ}
theorem remain_nonneg (k n : ℕ) : 0 ≤ remain k n := by
  unfold remain rate
  split <;> positivity

theorem remain_le (k n : ℕ) : remain k n ≤ rate k ^ n := by
  unfold remain rate
  split <;> first | exact le_rfl | positivity

theorem remain_flag (k n : ℕ) : flag (0 < n) ≤ remain k n := by
  have hr := rate_four k
  unfold flag remain
  split
  · exact one_le_pow₀ (by linarith)
  · exact le_rfl

theorem remain_step (k : ℕ) (h : m ≤ n) :
    rate k * remain k m ≤ remain k n * (1 + rate k * flag (n ≤ m)) := by
  have hk := rate_four k
  have hr : 1 ≤ rate k := by linarith
  by_cases he : n ≤ m
  · rw [flag,ite_eq_left he,mul_one,le_antisymm h he,mul_add,mul_one,mul_comm]
    exact le_add_of_nonneg_left (remain_nonneg _ _)
  rw [flag,ite_eq_right he,mul_zero,add_zero,mul_one]
  have hpos : 0 < n := by omega
  rw [show remain k n = rate k ^ n by simp [remain,hpos]]
  apply (mul_le_mul_of_nonneg_left (remain_le k m) (by linarith : 0 ≤ rate k)).trans
  rw [← pow_succ']
  exact pow_le_pow_right₀ hr (by omega)

theorem mean_remain {D : Type} [Fintype D] [Nonempty D] {f : D → ℕ} (h : ∀ y, f y ≤ n)
    (hp : 0 < n → rate k * prob (fun y => n ≤ f y) ≤ 2) :
    rate k * mean (fun y => remain k (f y)) ≤ 3 * remain k n := by
  have hh := mean_mono (fun y => remain_step k (h y))
  rw [mean_mul,mean_mul,mean_add,mean_const,mean_mul] at hh
  apply hh.trans
  by_cases hn : 0 < n
  · rw [mul_comm 3]
    apply mul_le_mul_of_nonneg_left _ (remain_nonneg _ _)
    exact (add_le_add le_rfl (hp hn)).trans (by norm_num)
  · rw [remain,ite_eq_right hn,zero_mul,mul_zero]

theorem rate_pow (k b : ℕ) :
    (3:ℝ)^(4*b) * 2^((k+1)*b) ≤ rate k ^ (4*b) := by
  rw [pow_mul,pow_mul,pow_mul,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [rate,← pow_mul]
  have h : 3^4 * (2:ℝ)^(k+1) ≤ 2^7*2^(k+1) := by gcongr;norm_num
  rw [← pow_add] at h
  exact h.trans (pow_le_pow_right₀ (by norm_num) (by omega))

theorem rare_decay {Ω : Type} [Fintype Ω] {P : Ω → Prop}
    (hp : rate k ^ (4*b)*prob P ≤ 3^(4*b)*rate k ^ d)
    (h : (k+2)*d+n ≤ (k+1)*b) : Rare P n := by
  have he := (mul_le_mul_of_nonneg_right (rate_pow k b) (prob_nonneg _)).trans hp
  rw [mul_assoc] at he
  have hh := le_of_mul_le_mul_left he (by positivity)
  have hr := rate_four k
  have hl : rate k ^ d * 2^n ≤ (2:ℝ)^((k+1)*b) := by
    rw [rate,← pow_mul,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) h
  apply le_of_mul_le_mul_left _ (show 0 < rate k ^ d by positivity)
  rw [mul_one,mul_comm (prob P),← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hl (prob_nonneg P)).trans hh

end Input
end ConnectedDS
