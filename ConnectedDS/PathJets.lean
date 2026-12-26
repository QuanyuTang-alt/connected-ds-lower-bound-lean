module

public import ConnectedDS.PortDeletion
public import ConnectedDS.Gram
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Reader

namespace Arms

set_option linter.unusedSectionVars false

open Border

variable {V W U K : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K]

variable {A B : Matrix V V ℤ} {Z Y : Matrix V K ℤ}

@[expose] def center (A : Matrix V V ℤ) (Z : Matrix V K ℤ) := A*(A*Z) - Z

/-- Short identities that force the two branches of each port. -/
structure Jets (A : Matrix V V ℤ) (Z : Matrix V K ℤ) : Prop where
  zz : Zᵀ * Z = 2 • (1 : Matrix K K ℤ)
  zy : Zᵀ * (A*Z) = 0
  yy : (A*Z)ᵀ * (A*Z) = 2 • (1 : Matrix K K ℤ)
  zw : Zᵀ * center A Z = 0
  yw : (A*Z)ᵀ * center A Z = 0
  ww : (center A Z)ᵀ * center A Z = 1
  we : (center A Z)ᵀ * (A * center A Z) = 0

theorem center_tag (h : Aᵀ = A) (Z : Matrix V K ℤ) (r : ℕ) :
    tagPow A (center A Z) r =
      (tagPow A Z (r+4) - tagPow A Z (r+2)) - (tagPow A Z (r+2) - tagPow A Z r) := by
  have hc : A * (A^r) = A^r * A := by rw [← pow_succ',← pow_succ]
  have hm : (A*(A*A^r)) = A^r * A * A := by rw [hc,← Matrix.mul_assoc,hc]
  simp only [tagPow,center,transpose_sub,transpose_mul,h,Matrix.sub_mul,Matrix.mul_sub]
  rw [show Zᵀ * A * A * A^r = Zᵀ * (A^r*A*A) by
    rw [← hm,← Matrix.mul_assoc,← Matrix.mul_assoc]]
  simp only [pow_succ,Matrix.mul_assoc]

theorem Jets.transfer (h : Jets A Z) (ha : Aᵀ = A) (hb : Bᵀ = B)
    (hm : ∀ r, r ≤ 8 → tagPow A Z r = tagPow B Y r) : Jets B Y := by
  have h0 := hm 0 (by decide)
  have h1 := hm 1 (by decide)
  have h2 := hm 2 (by decide)
  have h3 := hm 3 (by decide)
  have h4 := (center_tag ha Z 0).trans (Eq.trans (by
    rw [hm 4 (by decide),hm 2 (by decide),hm 0 (by decide)]) (center_tag hb Y 0).symm)
  have h5 := (center_tag ha Z 1).trans (Eq.trans (by
    rw [hm 5 (by decide),hm 3 (by decide),hm 1 (by decide)]) (center_tag hb Y 1).symm)
  have hzz := h.zz
  have hzy := h.zy
  have hyy := h.yy
  have hzw := h.zw
  have hyw := h.yw
  have hww := h.ww
  have hwe := h.we
  simp only [tagPow,pow_succ,pow_zero,Matrix.mul_one,Matrix.one_mul,
    transpose_mul,ha,Matrix.mul_assoc] at h0 h1 h2 h3 h4 h5 hyy
  refine ⟨h0.symm.trans hzz,h1.symm.trans hzy,?_,?_,?_,h4.symm.trans hww,h5.symm.trans hwe⟩
  · rw [transpose_mul,hb,Matrix.mul_assoc,← h2,hyy]
  · simp only [center,Matrix.mul_sub] at hzw ⊢
    rw [← h2,← h0,hzw]
  simp only [center,Matrix.mul_sub,transpose_mul,hb,ha,Matrix.mul_assoc] at hyw ⊢
  rw [← h3,← h1,hyw]

end Arms

end Reader
end ConnectedDS
