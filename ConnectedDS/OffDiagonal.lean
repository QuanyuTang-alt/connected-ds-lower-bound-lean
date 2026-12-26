module

public import ConnectedDS.PortDegree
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

structure Fit (P g η κ : ℝ) : Prop where
  scale : 1 ≤ P
  positive : 0 < κ
  small : κ ≤ 1/100
  cost : 0 ≤ η
  safe : 100*η ≤ κ
  gap : 1 ≤ g
  double : 16*g*η^2 ≤ κ*P

structure FitPort (A : Probe U K n T) (P κ t : ℝ) : Prop where
  close : ∀ i j, |P*A.error t i j - A.atPorts i j| ≤ κ
  norm : NormBound (A.error t) (2/P)

theorem fit_port {X : Probe U K n T} {t : ℝ} (h : Middle n T P t)
    (hh : ∀ i, 16*deg X.B (X.v i) ≤ κ*P)
    (hc : 0 < κ) (hk : κ ≤ 1/100) (ht : |P-t| ≤ κ*P/4) :
    FitPort X P κ t := by
  have hv (i j : K) : |X.atPorts i j| ≤ 1 := by
    rw [abs_of_nonneg (X.edge.ge _ _)]
    exact X.edge.le _ _
  have ha (i j : K) : |P*X.error t i j - X.atPorts i j| ≤ κ := by
    have he := X.r.error h (X.v i) (X.v j)
    change P*|t*X.error t i j-X.atPorts i j| ≤ _ at he
    apply le_of_mul_le_mul_left _ h.tpos
    rw [← abs_of_pos h.tpos,← abs_mul,abs_of_pos h.tpos]
    rw [show t*(P*X.error t i j-X.atPorts i j) =
      P*(t*X.error t i j-X.atPorts i j)+(P-t)*X.atPorts i j by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos h.pos]
    have hz := mul_le_mul_of_nonneg_left (hv i j) (abs_nonneg (P-t))
    linarith [hh i,hh j,mul_le_mul_of_nonneg_left h.low hc.le]
  refine ⟨ha,fun i j => ?_⟩
  apply (le_div_iff₀ h.pos).mpr
  rw [mul_comm,← abs_of_pos h.pos,← abs_mul]
  linarith [abs_sub_abs_le_abs_sub (P * X.error t i j) (X.atPorts i j),ha i j,hv i j]

theorem NormBound.sharp {E : Matrix K K ℝ} {w : K → ℝ}
    (he : NormBound E (2/P)) (hm : ∑ j, |w j| ≤ η) (h : Fit P g η κ)
    (hp : 200 ≤ P) : Weak w E η (2/P) := by
  have hp' : 0 < P := by linarith
  exact ⟨hm,he,by positivity,(div_le_iff₀ hp').mpr (by linarith),
    by linarith [h.safe,h.small]⟩

end Reader
end ConnectedDS
