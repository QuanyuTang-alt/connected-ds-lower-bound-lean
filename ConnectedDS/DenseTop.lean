module

public import ConnectedDS.Degrees
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Real
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Reader

set_option linter.unusedSectionVars false

variable {V J I : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  [Fintype I] [DecidableEq I]

variable {M : Matrix V V ℝ}

/-- Coarse spectral and edge-density conditions. -/
structure DenseTop (D : Frame M I) (o : I) (n : ℝ) : Prop where
  order : (Fintype.card V : ℝ) = n
  pos : 0 < n
  low : 499*n/1000 ≤ D.val o
  high : D.val o ≤ 501*n/1000
  small : ∀ k, k ≠ o → D.val k ≤ n/1000
  many : 499*n^2/1000 ≤ massOf M

namespace DenseTop
variable {D : Frame M I} {o : I} {n : ℝ} (h : DenseTop D o n)
include h

theorem top_sq (i : V) (a : Binary M) : n * D.vec o i ^ 2 ≤ 9 := by
  rw [← h.order];exact D.weight_bound a o (by rw [h.order];linarith [h.low,h.pos]) i

theorem uniform : 99*n/100 ≤ (D.vec o ⬝ᵥ (1:V → ℝ))^2 := by
  let x := (1:V → ℝ)
  have hm : massOf M ≤ (n/1000) * n + (501*n/1000)*D.coef x o ^ 2 := by
    have he : ∑ k, D.coef x k ^ 2 = n := by rw [D.parseval,total_ones,h.order]
    have ha (k : I) : D.val k ≤ n/1000 + if k = o then 501*n/1000 else 0 := by
      split_ifs with hk
      · rw [hk];linarith [h.high,h.pos]
      simpa using h.small k hk
    have hh := sum_le_sum (s := univ) (fun k _ =>
      mul_le_mul_of_nonneg_right (ha k) (sq_nonneg (D.coef x k)))
    simp only [add_mul,sum_add_distrib,← D.quad,← Finset.mul_sum,he,ite_mul,zero_mul,
      sum_ite_eq',mem_univ,ite_true] at hh
    exact hh
  change 99*n/100 ≤ D.coef x o ^ 2
  apply le_of_mul_le_mul_left _ h.pos
  linarith [h.many,sq_nonneg n]

theorem aligned (a : Binary M) (i : V) (hd : deg M i ≤ 3*n/5) :
    D.val o ^ 2 * D.vec o i ^ 2 ≤ 9/10 * deg M i := by
  let c := D.vec o ⬝ᵥ (1 : V → ℝ)
  have hc : c^2 ≤ n := (schwarz _ _).trans_eq (by rw [D.unit,total_ones,h.order,one_mul])
  let z := n • D.vec o - c • (1 : V → ℝ)
  have hz : z ⬝ᵥ z ≤ n^2/100 := by
    have he : (1:V → ℝ) ⬝ᵥ D.vec o = c := dotProduct_comm _ _
    simp only [z,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
      D.unit,he,total_ones,h.order]
    change n*(n*1 - c*c) - c*(n*c - c*n) ≤ _
    linarith [mul_le_mul_of_nonneg_left (show 99*n/100 ≤ c^2 from h.uniform) h.pos.le]
  have hx : (M i ⬝ᵥ z)^2 ≤ deg M i * (n^2/100) := by
    apply (schwarz _ _).trans
    rw [a.degree]
    exact mul_le_mul_of_nonneg_left hz (a.degree_ge i)
  have hy : (c * deg M i)^2 ≤ 3/5 * n^2 * deg M i := by
    rw [mul_pow]
    have h1 := mul_le_mul_of_nonneg_left hd (a.degree_ge i)
    linarith [mul_le_mul_of_nonneg_right hc (sq_nonneg (deg M i)),
      mul_le_mul_of_nonneg_left h1 h.pos.le]
  have he : n*(D.val o*D.vec o i) = M i ⬝ᵥ z + c * deg M i := by
    have ha : M i ⬝ᵥ (1:V → ℝ) = deg M i := by simp [dotProduct,deg]
    rw [← D.row_eq,show z = n • D.vec o - c • (1 : V → ℝ) from rfl,dotProduct_sub,dotProduct_smul,dotProduct_smul,
      smul_eq_mul,smul_eq_mul,ha,sub_add_cancel]
  have hm : (n*(D.val o*D.vec o i))^2 ≤ 9/10 * n^2 * deg M i := by
    rw [he]
    linarith [sq_nonneg (4*(M i ⬝ᵥ z)-c*deg M i),
      mul_nonneg (sq_nonneg n) (a.degree_ge i)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos h.pos)
  linarith
end DenseTop

end Reader
end ConnectedDS
