module

public import ConnectedDS.PreBands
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

variable {P ρ n : ℝ} {o : I} {w : H → I} {p : H → ℕ} {D : Frame (plug s B A) I}

variable {t R : ℝ} {f : H → U} {E : Frame (join p B f) I}

namespace Base
variable (c : Base B n t) (l : Layout p n P t R)
include c

theorem cap_count (E : Frame (join p B f) I) :
    (univ.filter (fun i => t < E.val i)).card ≤ Fintype.card H + 1 := by
  obtain ⟨z,hz⟩ := c.remainder
  let C : Matrix (H ⊕ Unit) (Space U p) ℝ :=
    of (Sum.elim (tag U p) (fun _ => mount p z))
  have he : Fintype.card (H ⊕ Unit) = Fintype.card H + 1 := by simp
  rw [← he]
  apply E.count_above C
  intro x hx
  have hi (i : H) : piece x i = 0 := by
    rw [← dot_tag,dotProduct_comm]
    exact congrFun hx (.inl i)
  have hj : z ⬝ᵥ exterior x = 0 := by
    rw [dotProduct_comm,← dot_mount,dotProduct_comm]
    exact congrFun hx (.inr ())
  rw [join,plug_form]
  simp only [hi,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,add_zero,sum_const_zero]
  exact (hz _ hj).trans (mul_le_mul (by linarith [c.radius]) (exterior_bound x)
    (self_ge _) c.radius.le)

include l

theorem join_interval (f : H → U) (x : Space U p → ℝ) :
    -t * (x ⬝ᵥ x) ≤ x ⬝ᵥ (join p B f *ᵥ x) ∧
    x ⬝ᵥ (join p B f *ᵥ x) ≤ 501*n/1000 * (x ⬝ᵥ x) := by
  rw [join,plug_form]
  have hl := sum_le_sum (s := univ) fun i _ => (cross_control l x f i).1
  have hh := sum_le_sum (s := univ) fun i _ => (cross_control l x f i).2
  rw [sum_const,card_univ,nsmul_eq_mul] at hl hh
  constructor
  · linarith only [hl,c.lower (exterior x),mul_le_mul_of_nonneg_left (exterior_bound x)
      c.radius.le,mul_le_mul_of_nonneg_right l.cross (self_ge x)]
  · have he := (c.upper (exterior x)).trans (mul_le_mul_of_nonneg_left (exterior_bound x)
      (by linarith [c.pos,c.radius]))
    linarith only [he,hh,mul_le_mul_of_nonneg_right c.tiny (self_ge x),
      mul_le_mul_of_nonneg_right l.volume (self_ge x),mul_nonneg c.pos.le (self_ge x)]

theorem join_range (E : Frame (join p B f) I) (k : I) :
    -t ≤ E.val k ∧ E.val k ≤ 501*n/1000 := by
  have h := c.join_interval l f (E.vec k)
  rwa [E.at_vec,E.unit,mul_one,mul_one] at h

theorem near_size (E : Frame (join p B f) I) (i : H) :
    ∃ k, |E.val k - p i| < R := by
  have hp : 0 < (p i:ℝ) := by linarith [c.radius,l.pos,l.gap,l.low i]
  apply E.near (tag U p i) _ _ l.pos.le
  rw [join,Frame.tag_residual,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    mount_norm,load_eq (direct_bit f),direct_load,norm_tag,mul_one]
  exact mul_lt_mul_of_pos_right (l.narrow i) hp

end Base

end Reader
end ConnectedDS
