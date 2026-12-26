module

public import ConnectedDS.Residual
import Mathlib.Tactic.FieldSimp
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

variable {n T P t : ℝ}

structure Middle (n T P t : ℝ) : Prop where
  pos : 0 < P
  size : 100*P ≤ n
  short : T ≤ P/4
  low : P/2 ≤ t
  high : t ≤ 2*P

theorem Middle.tpos (h : Middle n T P t) : 0 < t := by linarith [h.pos,h.low]
theorem Middle.npos (h : Middle n T P t) : 0 < n := by linarith [h.pos,h.size]

namespace Frame
variable (D : Frame M I)

@[expose] def pole (t : ℝ) := D.block (fun k => 1/(t - D.val k))
@[expose] def err (t : ℝ) := t • D.pole t - 1

theorem block_sym (f : I → ℝ) : (D.block f)ᵀ = D.block f := by
  rw [block,transpose_mul,transpose_mul,transpose_transpose,diagonal_transpose,Matrix.mul_assoc]

theorem err_sym (t : ℝ) : (D.err t)ᵀ = D.err t := by
  rw [err,pole,transpose_sub,transpose_smul,transpose_one,block_sym]

theorem invert (h : ∀ k, t ≠ D.val k) :
    t • D.pole t - D.pole t * M = 1 := by
  have hh := congrArg (D.pole t * ·) D.repr
  rw [hh,pole,block_mul,← D.block_one]
  apply Matrix.ext
  intro i j
  rw [Matrix.sub_apply, Matrix.smul_apply,smul_eq_mul,block_apply,block_apply,block_apply,
    Finset.mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  have hn := sub_ne_zero.mpr (h k)
  field_simp

theorem solve (h : ∀ k, t ≠ D.val k) {x y : V → ℝ} (hy : t • x = M *ᵥ x + t • y) :
    x = y + D.err t *ᵥ y := by
  have he := congrArg (D.pole t *ᵥ ·) hy
  simp only [mulVec_add,mulVec_smul,mulVec_mulVec] at he
  have ha := congrArg (· *ᵥ x) (D.invert h)
  simp only [sub_mulVec,smul_mulVec,one_mulVec] at ha
  rw [err,sub_mulVec,smul_mulVec,one_mulVec]
  rw [he,add_sub_cancel_left] at ha
  rw [← ha,add_sub_cancel]

theorem correction (h : ∀ k, t ≠ D.val k) (i j : V) :
    t*D.err t i j = M i j +
      ∑ k, D.val k ^ 2 / (t-D.val k) * D.vec k i * D.vec k j := by
  have he : (1 : Matrix V V ℝ) i j = ∑ k, 1 * D.vec k i * D.vec k j := by
    rw [← D.block_one,D.block_apply]
  rw [err,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,pole,block_apply,he,
    D.entry i j,Finset.mul_sum,← sum_sub_distrib,Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  have hn := sub_ne_zero.mpr (h k)
  field_simp
  ring

end Frame

namespace Residual
variable (r : Residual M n T) (h : Middle n T P t)
include r h

theorem away (k : V) : P/4 ≤ |t-r.E.val k| ∧ |t-r.E.val k| ≤ 2*n := by
  by_cases he : k = r.o
  · rw [he]
    have hl := r.top
    have hu := r.bound
    rw [abs_of_nonpos (by linarith [h.high,h.size,h.pos] : t - r.E.val r.o ≤ 0)]
    constructor <;> linarith [h.high,h.size,h.pos,h.low]
  obtain ⟨hl,hu⟩ := abs_le.mp (r.small k he)
  rw [abs_of_nonneg (show 0 ≤ t-r.E.val k by linarith [h.pos,h.low,h.short])]
  constructor <;> linarith [h.high,h.size,h.pos,h.low,h.short]

theorem regular (k : V) : t ≠ r.E.val k := sub_ne_zero.mp (abs_pos.mp
  ((show 0 < P/4 by linarith [h.pos]).trans_le (r.away h k).1))

end Residual

end Reader
end ConnectedDS
