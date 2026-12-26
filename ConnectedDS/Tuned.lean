module

public import ConnectedDS.OffDiagonal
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

variable {U K L : Type} [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K]
    [Fintype L] [DecidableEq L] {p : L × K → ℕ} {α : L × K → ℝ}
    {f f' : L × K → U} {v : K → U} {n P b D g W : ℝ} {o : L}

variable {T R ρ η τ κ d : ℝ}

variable {X : Probe U K n T} {z w θ : K → ℝ} {i : K} {t : ℝ} {m : ℕ}

theorem Fit.pp (h : Fit P g η κ) : 0 < P := by linarith [h.scale]
theorem Fit.gp (h : Fit P g η κ) : 0 < g := by linarith [h.gap]

theorem Fit.tail (h : Fit P g η κ) (q : Wave (X.error t) w i t m z)
    (a : Weak w (X.error t) η (2/P)) : P * tailSize i z ≤ 4*η := by
  have hd := mul_le_mul_of_nonneg_left (q.size a) h.pp.le
  have hh : P * (2*η*(2/P)) = 4*η := by
    have := h.pp
    field_simp
    ring
  rwa [hh] at hd

theorem tuned (h : Fit P g η κ) (x : FitPort X P κ t)
    (q : Wave (X.error t) w i t m z) (a : Weak w (X.error t) η (2/P))
    {j : K} (hj : j ≠ i) :
    |P*(z j + (X.error t *ᵥ z) j) - X.atPorts j i| ≤ 2*κ := by
  have h1 := x.norm.perturb q.normalized j
  have h2 := h.tail q a
  have hz := mul_le_mul_of_nonneg_left (coord_tail z hj) h.pp.le
  have hp := mul_le_mul_of_nonneg_left h1 h.pp.le
  rw [show P*(2/P * tailSize i z) = 2*tailSize i z by have := h.pp;field_simp] at hp
  rw [abs_le]
  have hq := abs_le.mp (x.close j i)
  have hs := mul_le_mul_of_nonneg_right h.scale (tail_ge i z)
  have hu := mul_le_mul_of_nonneg_left (le_abs_self (z j)) h.pp.le
  have hv := mul_le_mul_of_nonneg_left (neg_le_abs (z j)) h.pp.le
  have ha := mul_le_mul_of_nonneg_left
    (le_abs_self ((X.error t *ᵥ z) j - X.error t j i)) h.pp.le
  have hb := mul_le_mul_of_nonneg_left
    (neg_le_abs ((X.error t *ᵥ z) j - X.error t j i)) h.pp.le
  constructor <;> linarith [h.safe,h.positive]

theorem scaled (h : Fit P g η κ) (x : FitPort X P κ t)
    (q : Wave (X.error t) w i t m z) (a : Weak w (X.error t) η (2/P))
    {j : K} (hj : j ≠ i) {u : ℝ} (hu : |u| ≤ 1) (hw : |g*w j-u| ≤ κ) :
    |P*g*z j - u*X.atPorts i j| ≤ 5*κ := by
  have hb : |g*w j| ≤ 2 := by
    linarith [abs_sub_abs_le_abs_sub (g*w j) u,h.small]
  have hc : |X.atPorts j i| ≤ 1 := by
    rw [abs_of_nonneg (X.edge.ge _ _)]
    exact X.edge.le _ _
  have hd := tuned h x q a hj
  rw [X.edge.symm,show P*g*z j-u*X.atPorts j i =
    (g*w j)*(P*(z j + (X.error t *ᵥ z) j)-X.atPorts j i)+(g*w j-u)*X.atPorts j i by
      linarith [congrArg (P*g*·) (q.off j hj)]]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul (g*w j-u)]
  linarith [mul_le_mul hb hd (abs_nonneg _) (by norm_num),
    mul_le_mul hw hc (abs_nonneg _) h.positive.le]

end Reader
end ConnectedDS
