module

public import ConnectedDS.Slot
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

variable {K : Type} [Fintype K] [DecidableEq K] {v : K → U} {t : ℝ} {f : H → K}
    {E : Matrix K K ℝ} {l : H}

variable {i : K} {z W : K → ℝ} {η e : ℝ}

variable {E' : Matrix K K ℝ} {z' : K → ℝ} {b : ℕ}

theorem NormBound.perturb (h : NormBound E e) (hz : z i = 1) (j : K) :
    |(E *ᵥ z) j - E j i| ≤ e * tailSize i z := by
  rw [mulVec,dotProduct,← add_sum_erase univ _ (mem_univ i), hz,mul_one,add_sub_cancel_left,
    tailSize,Finset.mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => by
    rw [abs_mul];exact mul_le_mul_of_nonneg_right (h _ _) (abs_nonneg _))

namespace Wave
variable (q : Wave E W i t b z) (q' : Wave E' W i t b z')
  (h : Weak W E η e) (h' : Weak W E' η e) (ht : 0 < t)
include q q' h h' ht

theorem same : (E *ᵥ z) i = (E' *ᵥ z') i := by
  have ha := q.balance h ht
  have hb := q'.balance h' ht
  exact add_left_cancel (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one ha) (ha.trans hb.symm))

theorem close_diag : |E i i - E' i i| ≤ 4*η*e^2 := by
  have hh := q.same q' h h' ht
  have hl := (h.entries.perturb q.normalized i).trans
    (mul_le_mul_of_nonneg_left (q.size h) h.pos)
  have hr := (h'.entries.perturb q'.normalized i).trans
    (mul_le_mul_of_nonneg_left (q'.size h') h'.pos)
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp hl).1,(abs_le.mp hl).2,(abs_le.mp hr).1,(abs_le.mp hr).2]

theorem cancel (hs : E'ᵀ = E') : z' ⬝ᵥ ((E-E') *ᵥ z) = 0 := by
  rw [sub_mulVec,dotProduct_sub,sub_eq_zero,dotProduct_mulVec z' E',← mulVec_transpose,hs]
  rw [dotProduct,dotProduct]
  apply sum_congr rfl
  intro j _
  by_cases hj : j = i
  · rw [hj,q.normalized,q'.normalized,q.same q' h h' ht,one_mul,mul_one]
  have ha := q.off j hj
  have hb := q'.off j hj
  by_cases hw : W j = 0
  · rw [hw,zero_mul] at ha hb
    rw [ha,hb,zero_mul,mul_zero]
  apply mul_left_cancel₀ hw
  linarith [congrArg (z' j * ·) ha,congrArg (z j * ·) hb]
end Wave

end Reader
end ConnectedDS
