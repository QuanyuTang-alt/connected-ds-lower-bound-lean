module

public import ConnectedDS.Probes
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

structure Light (X : Probe U K n T) (d : ℝ) : Prop where
  degree : ∀ i, deg X.B (X.v i) ≤ d
  edges : ∀ i j, X.atPorts i j = 1

@[expose] def expense (P n η d : ℝ) := 4*n^2*(16*d/P^2 + 16*P*η*(10*n/P^2)^2)
namespace Readout
variable {X Y : Probe U K n T} (c : Readout X Y p α P R g ρ η)
include c

theorem variation_err (l : L × K) :
    |α l * X.error (α l) l.2 l.2 - α l * Y.error (α l) l.2 l.2| ≤
      8*P*η*(10*n/P^2)^2 := by
  rw [← mul_sub,abs_mul,abs_of_pos (c.samples.mid l).tpos]
  have h := c.diag l
  have hh := mul_le_mul (c.samples.mid l).high h (abs_nonneg _) (by linarith [c.prec.big])
  linarith

theorem comp_degree {d : ℝ} (a : Light X d) (i : K) {u v : L}
    (hv : α (u,i) + 1 ≤ α (v,i)) : deg Y.B (Y.v i) ≤ expense P n η d := by
  let s := α (u,i)
  let t := α (v,i)
  let Δ := t-s
  have hd : 1 ≤ Δ := by unfold Δ t s;linarith
  have h1 := c.samples.mid (u,i)
  have h2 := c.samples.mid (v,i)
  have ht : s < t := by unfold s t;linarith
  have hx := (X.r.variation h1 h2 ht (X.v i)).2
  have hy := (Y.r.variation h1 h2 ht (Y.v i)).1
  let q := s*X.error s i i - t*X.error t i i
  let r := s*Y.error s i i - t*Y.error t i i
  change P^2*q ≤ 16*Δ*deg X.B (X.v i) at hx
  change Δ*deg Y.B (Y.v i) ≤ 4*n^2*r at hy
  have hε := c.variation_err (u,i)
  have hε' := c.variation_err (v,i)
  have hm : r ≤ q + 16*P*η*(10*n/P^2)^2 := by
    unfold r q s t
    linarith [(abs_le.mp hε).1,(abs_le.mp hε').2]
  have ha : 0 ≤ 16*P*η*(10*n/P^2)^2 := by
    have := (c.weak (u,i) X).nonneg
    have := h1.pos
    positivity
  have hh : q ≤ Δ*(16*d/P^2) := by
    have hp := h1.pos
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (a.degree i) (by linarith : 0 ≤ 16*Δ)]
  have he : r ≤ Δ * (16*d/P^2 + 16*P*η*(10*n/P^2)^2) := by
    linarith [mul_le_mul_of_nonneg_right hd ha]
  apply le_of_mul_le_mul_left _ (by linarith : 0 < Δ)
  unfold expense
  linarith [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4*n^2)]

end Readout

end Reader
end ConnectedDS
