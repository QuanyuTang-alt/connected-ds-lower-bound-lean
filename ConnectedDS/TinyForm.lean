module

public import ConnectedDS.FormExists
public import ConnectedDS.ModularBorder
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Border
abbrev Tiny := Matrix (Fin 2) (Fin 2) ℤ

structure Target (d : ℕ) (u : ℤ) (H : Tiny) (z : Fin 2 → ZMod d) : Prop where
  det : |H.det| = d
  congr : ∀ i j, (H i j : ZMod d) = -(u : ZMod d) * z i * z j
  symm : Hᵀ = H
  parity : reduceM 2 H = 1
  size : Bounded H (8*d)

theorem tiny_exists {d : ℕ} {u : ℤ} (hd : Odd d) (hu : IsUnit (u : ZMod d)) :
    ∃ H z, Target d u H z := by
  obtain ⟨a,b,c,h,ha,hb,hc,h₁,h₂,h₃⟩ := BinaryForm.binary_form hd hu
  obtain ⟨z,w,hz,hw,hw'⟩ := h.modEq
  refine ⟨!![a,b; b,c],![z,w],?_,?_,?_,?_,?_⟩
  · rw [Matrix.det_fin_two]
    exact h.discr
  · intro i j
    fin_cases i <;> fin_cases j
    · exact hz
    · exact hw
    · exact hw.trans (by change -(u:ZMod d)*z*w = -u*w*z;ring)
    · exact hw'
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · ext i j
    fin_cases i <;> fin_cases j
    · exact ha.intCast_zmod_two
    · exact hb.intCast_zmod_two
    · exact hb.intCast_zmod_two
    · exact hc.intCast_zmod_two
  · intro i j
    rw [Nat.cast_mul,Nat.cast_ofNat]
    fin_cases i <;> fin_cases j
    · exact h₁
    · exact h₂
    · exact h₂
    · exact h₃

end Border
end ConnectedDS
