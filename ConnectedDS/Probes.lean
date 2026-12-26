module

public import ConnectedDS.WavePair
public import ConnectedDS.Variation
public import ConnectedDS.OrderPorts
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

variable {T R ρ η τ : ℝ}

/-- A residual matrix together with its ordered ports. -/
structure Probe (U K : Type) [Fintype U] [DecidableEq U] (n T : ℝ) where
  B : Matrix U U ℝ
  r : Residual B n T
  v : K → U
  inj : Function.Injective v

namespace Probe
variable (X : Probe U K n T)

@[expose] def error (t : ℝ) := (X.r.E.err t).submatrix X.v X.v

@[expose] def atPorts := X.B.submatrix X.v X.v

@[expose] def moments (k : ℕ) := (X.B^k).submatrix X.v X.v

@[expose] def Observes (p : L × K → ℕ) (α : L × K → ℝ) :=
  Reads p (X.v ∘ Prod.snd) X.B α

theorem error_sym (t : ℝ) : (X.error t)ᵀ = X.error t := by
  rw [error,transpose_submatrix,Frame.err_sym]

theorem moment_sym (k : ℕ) : (X.moments k)ᵀ = X.moments k := by
  rw [moments,transpose_submatrix,transpose_pow,X.r.E.sym]

theorem edge : Binary X.atPorts := X.r.binary.pull X.v

theorem rough {t : ℝ} (h : Middle n T P t) :
    NormBound (X.error t) (10*n/P^2) := fun _ _ => X.r.rough h _ _

end Probe

structure Readout (X Y : Probe U K n T) (p : L × K → ℕ) (α : L × K → ℝ)
    (P R g ρ η : ℝ) : Prop where
  left : X.Observes p α
  right : Y.Observes p α
  samples : Samples p α n T P ρ
  prec : Precision p n T P R g ρ η

@[expose] def fieldAt (p : L × K → ℕ) (α : L × K → ℝ) (l : L × K) :=
  rest p Prod.snd l (α l)

namespace Readout
variable {X Y : Probe U K n T}
    (c : Readout X Y p α P R g ρ η)
include c

theorem waves (l : L × K) :
    ∃ z z', Wave (X.error (α l)) (fieldAt p α l) l.2 (α l) (p l) z ∧
      Wave (Y.error (α l)) (fieldAt p α l) l.2 (α l) (p l) z' := by
  have hm := c.samples.mid l
  have hs := c.samples.slot c.prec l
  obtain ⟨z,hz⟩ := slot_wave X.r hm (c.left l) X.inj hs c.prec.zero
  obtain ⟨z',hz'⟩ := slot_wave Y.r hm (c.right l) Y.inj hs c.prec.zero
  exact ⟨z,z',hz,hz'⟩

theorem weak (l : L × K) (A : Probe U K n T) :
    Weak (fieldAt p α l) (A.error (α l)) η (10*n/P^2) := by
  have hm := c.samples.mid l
  exact (c.samples.slot c.prec l).weak _ (A.rough hm) (by have := hm.npos;positivity) c.prec.zero

theorem diag (l : L × K) :
    |X.error (α l) l.2 l.2 - Y.error (α l) l.2 l.2| ≤ 4*η*(10*n/P^2)^2 := by
  obtain ⟨z,z',h,h'⟩ := c.waves l
  exact h.close_diag h' (c.weak l X) (c.weak l Y) (c.samples.mid l).tpos

theorem equal (l : L × K) :
    ∃ z z', Wave (X.error (α l)) (fieldAt p α l) l.2 (α l) (p l) z ∧
      Wave (Y.error (α l)) (fieldAt p α l) l.2 (α l) (p l) z' ∧
      z' ⬝ᵥ ((X.error (α l) - Y.error (α l)) *ᵥ z) = 0 := by
  obtain ⟨z,z',h,h'⟩ := c.waves l
  exact ⟨z,z',h,h',h.cancel h' (c.weak l X) (c.weak l Y) (c.samples.mid l).tpos (Y.error_sym _)⟩
end Readout

end Reader
end ConnectedDS
