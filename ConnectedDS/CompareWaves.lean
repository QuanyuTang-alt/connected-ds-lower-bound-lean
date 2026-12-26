module

public import ConnectedDS.Combination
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

variable {F Q : Matrix K K ℝ} {z z' c : K → ℝ} {i : K} {S ξ A : ℝ}

variable {X Y : Probe U K n T}
@[expose] def scaledDiff (X Y : Probe U K n T) (t β : ℝ) :=
  β • (X.error t - Y.error t)

@[expose] def multiplier (X Y : Probe U K n T) (i : K) (θ : K → ℝ) (j : K) :=
  θ j * (X.atPorts i j + Y.atPorts i j)

theorem Fit.pair (h : Fit P g η κ) (h1 : P*tailSize i z ≤ 4*η)
    (h2 : P*tailSize i z' ≤ 4*η) :
    P*g*(tailSize i z' * tailSize i z) ≤ κ := by
  apply le_of_mul_le_mul_right _ h.pp
  have hh := mul_le_mul h2 h1 (mul_nonneg h.pp.le (tail_ge _ _))
    (by linarith [h.cost])
  linarith [mul_le_mul_of_nonneg_left hh h.gp.le,h.double]

theorem Fit.add (h : Fit P g η κ) (h1 : P*tailSize i z ≤ 4*η)
    (h2 : P*tailSize i z' ≤ 4*η) (j : K) (hj : j ≠ i) :
    |z j + z' j| ≤ 1 := by
  apply (abs_add_le _ _).trans
  linarith [coord_tail z hj,coord_tail z' hj,h.safe,h.small,
    mul_le_mul_of_nonneg_right h.scale (tail_ge i z),
    mul_le_mul_of_nonneg_right h.scale (tail_ge i z')]

theorem compare_wave (r : Readout X Y p α P R g ρ η)
    (h : Fit P g η κ) (l : L × K) (β : ℝ) (θ : K → ℝ)
    (hu : ∀ j, j ≠ l.2 → |θ j| ≤ 1)
    (hw : ∀ j, j ≠ l.2 → |g*fieldAt p α l j - θ j| ≤ κ)
    (hx : FitPort X P κ (α l)) (hy : FitPort Y P κ (α l))
    (he : NormBound (scaledDiff X Y (α l) β - rescale (P*g) Q) ξ)
    (ha : NormBound Q A) (hA : 0 ≤ A) (hξ : 0 ≤ ξ) :
    |combine Q l.2 (multiplier X Y l.2 θ)| ≤ 20*((Fintype.card K:ℝ)+1)*(κ*A+ξ) := by
  obtain ⟨z,z',hz,hz',h0⟩ := r.equal l
  have h1 := hx.norm.sharp (r.weak l X).mass h r.prec.big
  have h2 := hy.norm.sharp (r.weak l Y).mass h r.prec.big
  have hl := h.tail hz h1
  have hr := h.tail hz' h2
  have hf : (scaledDiff X Y (α l) β)ᵀ = scaledDiff X Y (α l) β := by
    rw [scaledDiff,transpose_smul,transpose_sub,Probe.error_sym,Probe.error_sym]
  have hc : z' ⬝ᵥ (scaledDiff X Y (α l) β *ᵥ z) = 0 := by
    rw [scaledDiff,smul_mulVec,dotProduct_smul,h0,smul_zero]
  refine combine_estimate he ha hA h.positive (by linarith [h.small]) hξ
    (one_le_mul_of_one_le_of_one_le h.scale h.gap) hf hz.normalized hz'.normalized hc
    (h.add hl hr) ?_ (h.pair hl hr)
  intro j hj
  have he1 := abs_le.mp (scaled h hx hz h1 hj (hu j hj) (hw j hj))
  have he2 := abs_le.mp (scaled h hy hz' h2 hj (hu j hj) (hw j hj))
  rw [multiplier,abs_le]
  constructor <;> linarith

end Reader
end ConnectedDS
