module

public import ConnectedDS.ArmMatrix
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

theorem tag_pair (hs : Aᵀ = A) (Z : Matrix V K ℤ) (a b : ℕ) :
    tagPow A Z (a+b) = (A^a*Z)ᵀ * (A^b*Z) := by
  rw [tagPow,transpose_mul,transpose_pow,hs,pow_add]
  simp only [Matrix.mul_assoc]

theorem tip_two (ha : (arm A Z)ᵀ = arm A Z) :
    tagPow (arm A Z) (tipD V K) 2 = Zᵀ * Z + 1 := by
  rw [tag_pair ha _ 1 1,pow_one,arm_d]
  simp [nextD,stack_pair]

theorem tip_three (ha : (arm A Z)ᵀ = arm A Z) :
    tagPow (arm A Z) (tipD V K) 3 = Zᵀ * A * Z := by
  rw [tag_pair ha _ 1 2,pow_one,pow_two,Matrix.mul_assoc _ (arm A Z),arm_d,arm_next]
  simp [nextD,lastD,stack_pair,Matrix.mul_assoc]

theorem tip_four (ha : (arm A Z)ᵀ = arm A Z) (hs : Aᵀ = A) :
    tagPow (arm A Z) (tipD V K) 4 =
      Zᵀ * A^2 * Z + ((Zᵀ*Z+1)ᵀ * (Zᵀ*Z+1) + 1) := by
  rw [tag_pair ha _ 2 2,pow_two,Matrix.mul_assoc _ (arm A Z),arm_d,arm_next]
  simp [lastD,stack_pair,Matrix.mul_assoc,pow_two,hs]

theorem tag_transfer (ha : Adjacency A) (hb : Adjacency B)
    (hz : ConnectedDS.Binary Z) (hy : ConnectedDS.Binary Y)
    (h : ∀ d, d ≤ 8 → tagPow (arm A Z) (start V K) d = tagPow (arm B Y) (start V K) d) :
    ∀ d, d ≤ 2 → tagPow A Z d = tagPow B Y d := by
  have h1 := (arm_good A Z ha hz).symm
  have h2 := (arm_good B Y hb hy).symm
  have hc (r : ℕ) (hr : r ≤ 4) :
      tagPow (arm A Z) (tipD V K) r = tagPow (arm B Y) (tipD V K) r := by
    conv_lhs => rw [← arm_center A Z,center_tag h1]
    rw [← arm_center B Y,center_tag h2,h (r+4) (by omega),
      h (r+2) (by omega),h r (by omega)]
  have h3 := hc 2 (by decide)
  rw [tip_two h1,tip_two h2] at h3
  have h0 := add_right_cancel h3
  intro d hd
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl|rfl|rfl
  · simpa [tagPow] using h0
  · have hh := hc 3 (by decide)
    rw [tip_three h1,tip_three h2] at hh
    simpa [tagPow] using hh
  have hh := hc 4 le_rfl
  rw [tip_four h1 ha.symm,tip_four h2 hb.symm,h0] at hh
  exact add_right_cancel hh

end Arms

end Reader
end ConnectedDS
