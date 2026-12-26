module

public import ConnectedDS.GadgetSector
public import ConnectedDS.Projection
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Filter Polynomial
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Cells
variable {B d : ℕ} {R K L D : Type} {a b : Fin B → L}
  {T : Board B R K L D} {u : Mirror (Fin B) (Fin B)}

open Board
variable {W : Type} [Fintype R] [Fintype W] [Fintype D] {H : Reader W K R D d}
set_option linter.unusedSectionVars false

theorem real_poly_eq {p q : Polynomial ℝ} (h : ∀ᶠ t in atTop, p.eval t = q.eval t) :
    p = q := by
  by_contra hn
  obtain ⟨t,ht,he⟩ := (h.and ((eventually_eval_ne_zero_cofinite (sub_ne_zero.mpr hn)).filter_mono
    atTop_le_cofinite)).exists
  exact he (by simp [ht])

theorem Stats.det (h : Stats T d a b) (hh : H.DisjointMarks)
    {p q : Polynomial ℝ} (he : ∀ᶠ t in atTop,
      (shift (T.component a) t).det * q.eval t = (shift (T.component b) t).det * p.eval t) :
    overR (spectrum (T.gadget a H).graph) * q =
      overR (spectrum (T.gadget b H).graph) * p := by
  obtain ⟨u,hu⟩ := h.align
  apply real_poly_eq
  filter_upwards [he,eventually_gt_atTop (0 : ℝ)] with t ht hpos
  have hg (c : Fin B → L) : (overR (spectrum (T.gadget c H).graph)).eval t =
      (shift (T.gadget c H).adj t).det := eval_spectrum _ _
  rw [eval_mul,eval_mul,hg,hg]
  rw [(T.gadget_sector a H hh).det_factor hpos.ne',
    (T.gadget_sector b H hh).det_factor hpos.ne',(hu.turn hh).det,
    mul_assoc _ _ (Polynomial.eval _ q),mul_assoc _ _ (Polynomial.eval _ p),
    mul_assoc _ _ (Polynomial.eval _ q),mul_assoc _ _ (Polynomial.eval _ p),ht]

variable [Fintype K] [DecidableEq K]
@[expose] def Emits (T : Board B R K L D) (a : Fin B → L) (z : Substitution K) :=
  ∀ᶠ t in atTop, compression (shift (T.component a) t) T.probes = diagonal (z.value t)

variable {z w : Substitution K}
theorem Emits.projects (h : Emits T a z) (hh : H.DisjointMarks) :
    (T.gadget a H).Projects z := by
  refine ⟨project (axisMap B R W) (T.gadget a H).cols,?_⟩
  unfold Emits at h
  filter_upwards [(T.gadget_sector a H hh).projects (T.gadget a H).cols,h] with t hh' ht
  rw [Marked.response,hh',T.probes_eq,ht]

theorem Emits.quiet (h : Emits T a z) (hh : H.DisjointMarks) :
    ∀ᶠ t in atTop, ((T.gadget a H).common z).value t =
      compression (shift (mute (T.gadget a H).adj (axisMap B R W) (T.component a)) t)
        (project (axisMap B R W) (T.gadget a H).cols) := by
  have hs := T.gadget_sector a H hh
  unfold Emits at h
  filter_upwards [(T.gadget a H).common_value z,hs.projects (T.gadget a H).cols,
    hs.projects_mute (T.gadget a H).cols,h] with t hc hp hm ht
  rw [hc,Marked.response,hp,T.probes_eq,ht,add_sub_cancel_right,hm]

theorem Stats.invariant (h : Stats T d a b) (hh : H.DisjointMarks)
    (ha : Emits T a z) (hb : Emits T b w) :
    ∀ᶠ t in atTop, ((T.gadget a H).common z).value t = ((T.gadget b H).common w).value t := by
  obtain ⟨u,hu⟩ := h.align
  filter_upwards [ha.quiet hh,hb.quiet hh,(hu.turn hh).response
    (project (axisMap B R W) (T.gadget a H).cols)] with t ha hb ht
  rw [ha,hb,ht,hu.turn_cols]

end Cells
end ConnectedDS
