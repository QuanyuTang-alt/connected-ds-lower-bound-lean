module

public import ConnectedDS.TailBound
public import ConnectedDS.ExactMoments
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

variable {U K L : Type} [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K]
    [Fintype L] [DecidableEq L] {p : L × K → ℕ} {α : L × K → ℝ}
    {f f' : L × K → U} {v : K → U} {n P b D g W : ℝ} {o : L}

variable {T R ρ η τ κ d : ℝ}

open Polynomial
variable {A B : Probe U K n T} {i j : K} {m r : ℕ} {t : ℝ}

namespace Probe
variable (A B : Probe U K n T)

@[expose] def value (P g : ℝ) (m : ℕ) (x : ℝ) :=
  Matrix.of fun i j => (A.test B P g m i j).eval x

@[expose] def line (P g : ℝ) (m : ℕ) (i : K) (c : K → ℝ) : ℝ[X] :=
  A.test B P g m i i + ∑ j ∈ univ.erase i, C (c j) * A.test B P g m i j

theorem eval_line (P g : ℝ) (m : ℕ) (i : K) (c : K → ℝ) (x : ℝ) :
    (A.line B P g m i c).eval x = combine (A.value B P g m x) i c := by
  simp only [line,eval_add,eval_finsetSum,eval_mul,eval_C,combine,value,of_apply]

theorem degree_line (P g : ℝ) (m : ℕ) (i : K) (c : K → ℝ) :
    (A.line B P g m i c).natDegree ≤ m+2 := by
  apply (natDegree_add_le _ _).trans
  refine max_le (A.degree_test ..) (natDegree_sum_le_of_forall_le _ _ ?_)
  intro j _
  exact natDegree_mul_le.trans (by rw [natDegree_C,zero_add];exact A.degree_test ..)

theorem rescale_value (m : ℕ) (hp : 0 < P) (hg : 0 < g) (x : ℝ) (i j : K) :
    rescale (P*g) (A.value B P g m x) i j = (A.raw B P m i j).eval x := by
  rw [rescale,value,of_apply,of_apply,test,eval_mul,eval_C,← mul_assoc]
  split
  · simp
  rw [mul_inv_cancel₀ (by positivity),one_mul]

theorem residual_value (h : Middle n T P t) (hg : 0 < g) (hT : 0 ≤ T)
    {ξ : ℝ} (hξ : tolerance n T P m ≤ ξ) :
    NormBound (scaledDiff A B t (A.den t*B.den t) -
      rescale (P*g) (A.value B P g m (P/t))) ξ := by
  intro i j
  rw [Matrix.sub_apply,scaledDiff,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,
    rescale_value A B m h.pos hg,A.raw_err B h,abs_mul,abs_mul]
  refine le_trans ?_ hξ
  unfold tolerance
  rw [sq]
  exact mul_le_mul
    (mul_le_mul (A.den_abs h) (B.den_abs h) (abs_nonneg _) ((abs_nonneg _).trans (A.den_abs h)))
    ((abs_sub _ _).trans (add_le_add (A.tail_abs h hT ..) (B.tail_abs h hT ..)))
    (abs_nonneg _) (mul_self_nonneg _)
end Probe

end Reader
end ConnectedDS
