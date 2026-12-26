module

public import ConnectedDS.FamilySize
public import ConnectedDS.StrongPlan
public import ConnectedDS.ScaleCosts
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

namespace Input
open Border Krylov
variable {K L n a b x i j c : ℕ}

/-- Integer counts for the comparison and generating families at every
admissible scale. The number of columns is independent of n and K. -/
theorem Window.families (h : Window n K) (hb : 20000 ≤ b) :
    ∃ A B, Families n (centres K) b (reach K) A B := by
  have hn := h.positive.trans h.floor
  have hr := h.space
  exact Input.families h.plan hb (by positivity)
    (by exact_mod_cast h.norm_cost) h.count h.condition hn (by omega) h.work h.waste

theorem Families.count {r : ℕ} {A B : Finset (Exterior n r b)} {D : ℝ}
    (h : Families n r b D A B) :
    (2:ℝ)^(((n-r).choose 2 : ℕ):ℝ) ≤ B.card := by
  rw [Real.rpow_natCast]
  exact_mod_cast h.total

theorem Families.comparison {r N : ℕ} {A B : Finset (Exterior n r b)} {D : ℝ}
    (h : Families n r b D A B) (hn : n ≤ N) :
    (A.card : ℝ) ≤ Real.exp (((16*b+7:ℕ):ℝ)*N)*B.card := by
  have he : (A.card:ℝ) ≤ (B.card:ℝ)*2^((16*b+7)*n) := by exact_mod_cast h.ratio
  apply he.trans
  rw [mul_comm (Real.exp _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h1 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  apply (pow_le_pow_left₀ (by norm_num) h1 _).trans
  rw [← Real.exp_natCast_mul,Nat.cast_mul,mul_one]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by positivity))

end Input
end ConnectedDS
