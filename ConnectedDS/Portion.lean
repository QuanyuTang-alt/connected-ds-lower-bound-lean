module

public import ConnectedDS.CliqueForm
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

variable {U H : Type} [Fintype U] [DecidableEq U] [Fintype H] [DecidableEq H]
    {s : H → ℕ} {B : Matrix U U ℝ} {A : Matrix U H ℝ}

namespace Frame
variable (D : Frame (plug s B A) I)

@[expose] def portion (i : H) (k : I) := D.coef (tag U s i) k ^ 2 / (s i:ℝ)
@[expose] def spill (k : I) := 1 - ∑ i, D.portion i k

theorem portion_ge (i : H) (k : I) : 0 ≤ D.portion i k := by
  unfold portion;positivity

theorem portion_sum {i : H} (hi : 0 < s i) : ∑ k, D.portion i k = 1 := by
  simp only [portion,← Finset.sum_div,D.parseval,norm_tag]
  exact div_self (by positivity)

theorem portion_mean {i : H} (hi : 0 < s i) :
    ∑ k, D.val k * D.portion i k = (s i : ℝ) := by
  simp only [portion,← mul_div_assoc,← Finset.sum_div,← D.quad,tag_action,dotProduct_smul,
    dotProduct_add,norm_tag,dot_mount]
  rw [show exterior (tag U s i) = 0 from rfl,zero_dotProduct,add_zero,smul_eq_mul,
    mul_div_cancel_right₀ _ (by positivity)]

theorem tag_residual (i : H) :
    plug s B A *ᵥ tag U s i - (s i:ℝ) • tag U s i =
      (s i:ℝ) • mount s (Aᵀ i) := by
  rw [tag_action,smul_add,add_sub_cancel_left]

theorem portion_variance {i : H} (hi : 0 < s i) :
    ∑ k, (D.val k - s i)^2 * D.portion i k = (s i:ℝ) * (Aᵀ i ⬝ᵥ Aᵀ i) := by
  simp only [portion,← mul_div_assoc,← Finset.sum_div,← D.residual,tag_residual,
    dotProduct_smul,smul_dotProduct,smul_eq_mul,dot_mount]
  rw [show exterior (mount s (Aᵀ i)) = Aᵀ i from rfl]
  rw [mul_comm, mul_div_cancel_right₀ _ (by positivity)]

theorem portion_at {i : H} (hi : 0 < s i) (k : I) :
    (D.val k - s i)^2 * D.portion i k =
      (s i:ℝ) * (Aᵀ i ⬝ᵥ exterior (D.vec k))^2 := by
  have he := D.coef_apply (tag U s i) k
  rw [tag_action] at he
  have hh : (D.val k - s i)*D.coef (tag U s i) k =
      (s i:ℝ) * (Aᵀ i ⬝ᵥ exterior (D.vec k)) := by
    simp only [coef,dotProduct_smul,dotProduct_add,smul_eq_mul,dot_mount] at he
    rw [coef,sub_mul,← he,dotProduct_comm (Aᵀ i)]
    ring
  rw [portion,← mul_div_assoc,← mul_pow,hh,mul_pow,sq (s i:ℝ)]
  rw [mul_assoc,mul_comm (s i:ℝ),mul_div_cancel_right₀ _ (by positivity)]

theorem portion_le {i : H} (hi : 0 < s i) (k : I) :
    D.portion i k ≤ ∑ j : Fin (s i), (D.vec k (.inr ⟨i,j⟩))^2 := by
  rw [portion,coef,dot_tag,div_le_iff₀ (by positivity),mul_comm _ (s i:ℝ)]
  simpa [piece] using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin (s i) => (1:ℝ))
    (fun j => D.vec k (.inr ⟨i,j⟩))

theorem exterior_le (hs : ∀ i, 0 < s i) (k : I) :
    exterior (D.vec k) ⬝ᵥ exterior (D.vec k) ≤ D.spill k := by
  rw [spill,le_sub_iff_add_le,← sq_total]
  have he := D.norm_one k
  rw [Fintype.sum_sum_type,Fintype.sum_sigma] at he
  exact le_trans (add_le_add (le_refl _) (sum_le_sum (fun i _ => D.portion_le (hs i) k))) he.le

theorem spill_ge (hs : ∀ i, 0 < s i) (k : I) : 0 ≤ D.spill k :=
  (self_ge _).trans (D.exterior_le hs k)

theorem portion_mid (hs : ∀ i, 0 < s i) (i : H) (k : I) :
    (D.val k - s i)^2 * D.portion i k ≤
      (s i:ℝ) * (Aᵀ i ⬝ᵥ Aᵀ i) * D.spill k := by
  rw [D.portion_at (hs i),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((schwarz _ _).trans
    (mul_le_mul_of_nonneg_left (D.exterior_le hs k) (self_ge _))) (Nat.cast_nonneg _)

end Frame

end Reader
end ConnectedDS
