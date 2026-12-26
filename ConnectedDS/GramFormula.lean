module

public import ConnectedDS.RectElim
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Filter
open scoped Classical
noncomputable section
namespace ConnectedDS

open PathPoly
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℝ) {t : ℝ}

theorem signed_det (hle : Fintype.card I ≤ Fintype.card J) (ht : t ≠ 0)
    (hu : ev t U ≠ 0) (hτ : ev t tau ≠ 0) :
    (shift (signedLevels A) t).det = (gramPencil (A * Aᵀ) t).det *
      ev t U ^ (Fintype.card J - Fintype.card I) := by
  rw [signedLevels,det_withPaths _ ht hτ,signed_shift,
    det_eliminate _ _ _ _ _ (gram_solution A (div_ne_zero hu hτ)),gram_complement A hu hτ,
    det_smul,det_smul,det_one,mul_one,Fintype.card_sum]
  exact gram_scalars hle hu hτ

theorem signed_response (ht : t ≠ 0) (hu : ev t U ≠ 0) (hτ : ev t tau ≠ 0)
    (hv : IsUnit (shift (signedLevels A) t).det) (x : I → ℝ) :
    responseAt (shift (signedLevels A) t) (levelZero (Sum.elim x 0)) =
      ev t U * ev t tau * responseAt (gramPencil (A * Aᵀ) t) x := by
  rw [signedLevels] at hv ⊢
  rw [response_withPaths _ ht hτ hv,signed_shift]
  rw [det_withPaths _ ht hτ,signed_shift] at hv
  have hw := isUnit_of_mul_isUnit_left hv
  have h1 := gram_solution A (div_ne_zero hu hτ)
  have h2 := gram_complement A hu hτ
  rw [response_keep h1 h2 hw]
  rw [det_eliminate _ _ _ _ _ h1,h2] at hw
  rw [response_scalar (inv_ne_zero (mul_ne_zero hu hτ)) (isUnit_of_mul_isUnit_left hw),
    inv_inv]

theorem gram_formula (hle : Fintype.card I ≤ Fintype.card J) :
    ∀ᶠ t : ℝ in atTop, (shift (signedLevels A) t).det = (gramPencil (A * Aᵀ) t).det *
      ev t U ^ (Fintype.card J - Fintype.card I) ∧
      ∀ x : I → ℝ, responseAt (shift (signedLevels A) t) (levelZero (Sum.elim x 0)) =
        ev t U * ev t tau * responseAt (gramPencil (A * Aᵀ) t) x := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),eventually_ev_ne U_monic.ne_zero,
    eventually_ev_ne tau_monic.ne_zero,
    (shift_asymptotics (tendsto_const_nhds (x := signedLevels A))).1] with t ht hu hτ hv
  exact ⟨signed_det A hle ht.ne' hu hτ,signed_response A ht.ne' hu hτ hv⟩

end ConnectedDS
