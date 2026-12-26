module

public import ConnectedDS.CellWave
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Cells

@[expose] def Binary (w : ℝ) : Prop := w = 0 ∨ w = 1
@[expose] def first (a : Bool) := if a then wave 0 else aux1
@[expose] def second (a : Bool) := if a then wave 1 else aux2
@[expose] def third (a : Bool) := if a then wave 2 else aux3

@[expose] def base (a : Bool) (w : ℝ) := if a || w != 0 then (1:ℝ)/2 else 0
@[expose] def zeroAmp (a : Bool) (w : ℝ) := if a && w == 0 then (1:ℝ)/2 else 0

/-- Adjacency from the fixed or variable family. -/
@[expose] def block (a : Bool) (w : ℝ) (p q : Label) : ℝ :=
  base a w + w/4 * (spin p * spin q + first a p * first a q +
    second a p * second a q - third a p * third a q) +
  zeroAmp a w * (wave 3 p * wave 3 q)

theorem block_symm (a w p q) : block a w p q = block a w q p := by unfold block; ring
theorem block_absent (p q) : block false 0 p q = 0 := by norm_num [block,base,zeroAmp]

theorem maj_sign {x y z : ℝ} (hx : x = 1 ∨ x = -1)
    (hy : y = 1 ∨ y = -1) (hz : z = 1 ∨ z = -1) :
    x+y+z-x*y*z = 2 ∨ x+y+z-x*y*z = -2 := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;> norm_num

theorem triple (a : Bool) (p : Label) : spin p * first a p * second a p = third a p := by
  cases a
  · exact aux_prod _
  · exact ord_prod _

theorem first_sign (a : Bool) (p : Label) : first a p = 1 ∨ first a p = -1 := by
  cases a
  · exact mul_sign (wave_cases 3 _) (wave_cases 0 _)
  · exact wave_cases 0 _

theorem second_sign (a : Bool) (p : Label) : second a p = 1 ∨ second a p = -1 := by
  cases a
  · exact mul_sign (wave_cases 0 _) (wave_cases 1 _)
  · exact wave_cases 1 _

theorem block_binary (a : Bool) {w : ℝ} (hw : SignValue w) (p q : Label) :
    Binary (block a w p q) := by
  have h := maj_sign (mul_sign (spin_cases p) (spin_cases q))
    (mul_sign (first_sign a p) (first_sign a q)) (mul_sign (second_sign a p) (second_sign a q))
  have he : third a p * third a q =
      spin p * spin q * (first a p * first a q) * (second a p * second a q) := by
    rw [← triple, ← triple a q]; ring
  unfold block
  rw [he]
  rcases hw with rfl|rfl|rfl
  · rcases mul_sign (wave_cases 3 p) (wave_cases 3 q) with hs|hs <;>
      cases a <;> norm_num [hs,Binary,base,zeroAmp]
  · rcases h with hs|hs <;> norm_num [hs,Binary,base,zeroAmp]
  · rcases h with hs|hs <;> norm_num [hs,Binary,base,zeroAmp]

end Cells
end ConnectedDS
