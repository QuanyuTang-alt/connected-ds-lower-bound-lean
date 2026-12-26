module

public import ConnectedDS.RandomGraph
public import ConnectedDS.Rademacher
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

@[expose] def centered (G : SimpleGraph I) : Matrix I I ℝ :=
  Matrix.of fun i j => if i = j then 0 else if G.Adj i j then (1:ℝ)/2 else -1/2

@[expose] def weight {d : ℕ} (e : I ≃ Fin d) (x : I → ℝ) (p : I × I) :=
  if e p.1 < e p.2 then x p.1*x p.2 else 0

omit [DecidableEq I] in
theorem weight_mass {d : ℕ} (e : I ≃ Fin d) {x : I → ℝ} (hx : x ⬝ᵥ x ≤ 1) :
    ∑ p, weight e x p ^ 2 ≤ 1 := by
  have hp : 0 ≤ x ⬝ᵥ x := sum_nonneg (fun _ _ => mul_self_nonneg _)
  calc
    _ ≤ ∑ p : I × I, (x p.1*x p.1)*(x p.2*x p.2) := by
      apply sum_le_sum
      intro p _
      unfold weight
      split
      · exact le_of_eq (by ring)
      · rw [zero_pow (by decide : 2 ≠ 0)]
        exact mul_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    _ = (x ⬝ᵥ x)*(x ⬝ᵥ x) := by rw [Fintype.sum_prod_type,dotProduct,sum_mul_sum]
    _ ≤ 1 := (mul_le_of_le_one_right hp hx).trans hx

theorem quadratic_sum {d : ℕ} (e : I ≃ Fin d) (x : I → ℝ) (y : I × I → Bool) :
    x ⬝ᵥ (centered (sample e y) *ᵥ x) = ∑ p, sign (y p)*weight e x p := by
  let f (i j : I) := sign (y (i,j))*weight e x (i,j)
  have hh (i j : I) :
      2*(x i*(centered (sample e y) i j*x j)) = f i j + f j i := by
    rcases lt_trichotomy (e i) (e j) with h|h|h
    · have hn : i ≠ j := fun he => h.ne (congrArg e he)
      simp [centered,hn,sample_lt e y h,f,sign,weight,h,h.not_gt]
      split <;> ring
    · obtain rfl := e.injective h
      simp [centered,f,weight]
    · have hn : i ≠ j := fun he => h.ne' (congrArg e he)
      simp [centered,hn,(sample e y).adj_comm i j,sample_lt e y h,f,sign,weight,h,h.not_gt]
      split <;> ring
  rw [Fintype.sum_prod_type]
  change _ = ∑ i, ∑ j, f i j
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  simp only [dotProduct,mulVec,mul_sum,hh,sum_add_distrib]
  rw [sum_comm (f := fun i j => f j i)]
  simp only [two_mul,sum_add_distrib]

theorem centered_tail {x : I → ℝ} (hx : x ⬝ᵥ x ≤ 1) {b : ℝ} (hb : 0 ≤ b)
    (hn : (n+1:ℝ) ≤ b^2) :
    Rare (fun G : SimpleGraph I => 2*b ≤ |x ⬝ᵥ (centered G *ᵥ x)|) n := by
  let e := Fintype.equivFin I
  have hh : ((n+1:ℕ):ℝ) ≤ b^2 := by push_cast;exact hn
  have h1 := sign_tail (weight e x) (weight_mass e hx) b hb hh
  have h2 := sign_tail (fun i => -weight e x i) (by simp only [neg_sq];exact weight_mass e hx) b hb hh
  apply sample_rare e
  apply (h1.or h2).mono _ le_rfl
  intro y hy
  rw [quadratic_sum,le_abs] at hy
  simpa only [mul_neg,sum_neg_distrib] using hy

end Concentration
end ConnectedDS
