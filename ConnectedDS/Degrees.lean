module

public import ConnectedDS.EigenTests
public import ConnectedDS.Transfers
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

@[expose] def massOf (M : Matrix V V ℝ) := (1 : V → ℝ) ⬝ᵥ (M *ᵥ 1)

@[expose] def deg (M : Matrix V V ℝ) (i : V) := ∑ j, M i j

theorem total_ones (V : Type) [Fintype V] :
    (1 : V → ℝ) ⬝ᵥ 1 = (Fintype.card V : ℝ) := by simp [dotProduct]

namespace Binary
variable (a : Binary M)
include a

theorem ge (i j : V) : 0 ≤ M i j := by rcases a.bit i j with h|h <;> simp [h]
theorem le (i j : V) : M i j ≤ 1 := by rcases a.bit i j with h|h <;> simp [h]

theorem degree (i : V) : M i ⬝ᵥ M i = deg M i := by
  rw [dotProduct,deg];apply sum_congr rfl;intro j _
  rcases a.bit i j with h|h <;> simp [h]

theorem degree_ge (i : V) : 0 ≤ deg M i := sum_nonneg fun j _ => a.ge i j

theorem degree_le (i : V) : deg M i ≤ Fintype.card V := by
  simpa [deg] using sum_le_sum (s := univ) (fun j _ => a.le i j)

theorem mass_eq (D : Frame M I) : massOf M = ∑ k, D.val k ^ 2 := by
  have he (i : V) : deg M i = ∑ k, D.val k ^ 2 * D.vec k i ^ 2 := by
    rw [← D.square,sq_total,a.degree]
  have hh : massOf M = ∑ i, deg M i := by simp [massOf,mulVec,dotProduct,deg]
  rw [hh]
  simp_rw [he]
  rw [sum_comm]
  simp_rw [← Finset.mul_sum,D.norm_one,mul_one]

theorem restrict_sq (i : V) (x : V → ℝ) (c : ℝ) (hb : ∀ j, x j ^ 2 ≤ c) :
    (M i ⬝ᵥ x)^2 ≤ deg M i ^ 2 * c := by
  let y := fun j => M i j * x j
  have hy : M i ⬝ᵥ x = M i ⬝ᵥ y := by
    simp only [dotProduct];apply sum_congr rfl; intro j _
    rcases a.bit i j with h|h <;> simp [y,h]
  rw [hy]
  apply (schwarz _ _).trans
  rw [a.degree,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (a.degree_ge i)
  rw [dotProduct,deg,sum_mul]
  apply sum_le_sum
  intro j _
  rcases a.bit i j with h|h
  · simp [y,h]
  simpa [sq,y,h] using hb j

end Binary

namespace Frame
variable (D : Frame M I)

theorem row_eq (i : V) (k : I) :
    M i ⬝ᵥ D.vec k = D.val k * D.vec k i := congrFun (D.eigen k) i

theorem row_bound (a : Binary M) (i : V) (k : I) :
    D.val k ^ 2 * D.vec k i ^ 2 ≤ deg M i := by
  rw [← mul_pow,← D.row_eq]
  exact (schwarz _ _).trans_eq (by rw [D.unit,a.degree,mul_one])

theorem weight_bound (a : Binary M) (k : I) (hl : (Fintype.card V:ℝ)/3 ≤ D.val k) (i : V) :
    (Fintype.card V : ℝ) * D.vec k i ^ 2 ≤ 9 := by
  have hn : 0 < (Fintype.card V:ℝ) := by
    let _ : Nonempty V := ⟨i⟩
    positivity
  have ha := (D.row_bound a i k).trans (a.degree_le i)
  apply le_of_mul_le_mul_left _ hn
  have hh := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hl 2) (sq_nonneg (D.vec k i))
  linarith

end Frame

end Reader
end ConnectedDS
