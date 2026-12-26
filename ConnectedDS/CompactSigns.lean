module

public import ConnectedDS.ReadCore
public import ConnectedDS.GraphSigns
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Reader

namespace Arms

set_option linter.unusedSectionVars false

open Border

variable {V W U K : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K]

variable {L H : Type} [Fintype L] [DecidableEq L] [Fintype H] [DecidableEq H]
  {p : L × K → ℕ} {n τ d : ℝ} {P : Marked V K}

theorem abs_sign (A : Matrix V V ℤ) {t : ℤ} (ht : t*t=1) :
    |((t:ℝ) • (1 : Matrix V V ℝ) - realM A).det| =
    (|(signed (-t) A).det|:ℤ) := by
  have h0 : (t:ℝ)*(t:ℝ)=1 := by exact_mod_cast ht
  have h1 : |(t:ℝ)|=1 := by
    rcases sign_cases ht with rfl|rfl <;> norm_num
  have h2 : (t:ℝ) • (1 : Matrix V V ℝ) - realM A = (t:ℝ) • realM (signed (-t) A) := by
    ext i j
    simp only [realM,signed,Matrix.smul_apply,Matrix.map_apply,Matrix.add_apply,Matrix.sub_apply,
      smul_eq_mul,Int.coe_castRingHom,Int.cast_add,Int.cast_mul,Int.cast_neg,Matrix.one_apply]
    split <;> push_cast <;> linarith [congrArg (· * (A i j:ℝ)) h0]
  have h3 : (realM (signed (-t) A)).det = ((signed (-t) A).det:ℝ) := by
    exact ((Int.castRingHom ℝ).map_det _).symm
  rw [h2,det_smul,abs_mul,abs_pow,h1,one_pow,one_mul,h3,Int.cast_abs]

theorem unit_coeff {A : Matrix V V ℤ} :
    Border.Units A ↔ ∀ t : ℤ, t*t = 1 →
      |((t:ℝ) • (1 : Matrix V V ℝ) - realM A).det| = 1 := by
  constructor
  · intro ha t ht
    rw [abs_sign A ht,ha (-t) (by rw [neg_mul_neg,ht]),Int.cast_one]
  intro ha t ht
  have ht' : -t*(-t) = 1 := by rw [neg_mul_neg,ht]
  have hh := ha (-t) ht'
  rw [abs_sign A ht',neg_neg] at hh
  exact_mod_cast hh

end Arms

end Reader
end ConnectedDS
