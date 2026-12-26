module

public import ConnectedDS.EntryBound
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

namespace Residual
variable {u : ℝ} (r : Residual M n T) (ht : Middle n T P t) (hu : Middle n T P u)
include r ht hu

theorem same_side (k : V) :
    P^2/16 ≤ (t-r.E.val k)*(u-r.E.val k) ∧ (t-r.E.val k)*(u-r.E.val k) ≤ 4*n^2 := by
  have hs : 0 ≤ (t-r.E.val k)*(u-r.E.val k) := by
    by_cases he : k = r.o
    · rw [he]
      exact mul_nonneg_of_nonpos_of_nonpos
        (by linarith [r.top,ht.size,ht.high,ht.pos]) (by linarith [r.top,hu.size,hu.high,hu.pos])
    have hh := (abs_le.mp (r.small k he)).2
    exact mul_nonneg (by linarith [ht.low,ht.short,ht.pos]) (by linarith [hu.low,hu.short,hu.pos])
  rw [← abs_of_nonneg hs,abs_mul]
  obtain ⟨h1,h2⟩ := r.away ht k
  obtain ⟨h3,h4⟩ := r.away hu k
  constructor
  · linarith [mul_le_mul h1 h3 (by linarith [ht.pos]) (abs_nonneg _)]
  linarith [mul_le_mul h2 h4 (abs_nonneg _) (by linarith [ht.npos])]

theorem variation (h : t < u) (i : V) :
    (u-t)*deg M i ≤ 4*n^2*(t*r.E.err t i i - u*r.E.err u i i) ∧
    P^2*(t*r.E.err t i i - u*r.E.err u i i) ≤ 16*(u-t)*deg M i := by
  let w := fun k => r.E.val k ^ 2 * r.E.vec k i ^ 2
  let v := fun k => (u-t) * w k / ((t-r.E.val k)*(u-r.E.val k))
  have he : t*r.E.err t i i - u*r.E.err u i i = ∑ k, v k := by
    rw [r.E.correction (r.regular ht),r.E.correction (r.regular hu),
      add_sub_add_left_eq_sub,← sum_sub_distrib]
    apply sum_congr rfl;intro k _
    have hh := sub_ne_zero.mpr (r.regular ht k)
    have hh' := sub_ne_zero.mpr (r.regular hu k)
    unfold v w
    field_simp
    ring
  have hd : deg M i = ∑ k, w k := by
    rw [← r.binary.degree,← sq_total,r.E.square]
  have hh (k : V) : 0 ≤ v k ∧
      (t-r.E.val k)*(u-r.E.val k)*v k = (u-t)*w k := by
    have hp := ht.pos
    have hq : 0 < (t-r.E.val k)*(u-r.E.val k) :=
      lt_of_lt_of_le (by positivity : 0 < P^2/16) (r.same_side ht hu k).1
    exact ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr h.le) (by unfold w;positivity)) hq.le,
      mul_div_cancel₀ _ hq.ne'⟩
  rw [he,hd]
  simp only [Finset.mul_sum]
  constructor
  · apply sum_le_sum; intro k _
    rw [← (hh k).2]
    exact mul_le_mul_of_nonneg_right (r.same_side ht hu k).2 (hh k).1
  apply sum_le_sum;intro k _
  linarith [(hh k).2,mul_le_mul_of_nonneg_right (r.same_side ht hu k).1 (hh k).1]
end Residual

end Reader
end ConnectedDS
