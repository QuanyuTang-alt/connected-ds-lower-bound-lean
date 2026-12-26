module

public import ConnectedDS.EntropyPoint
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

variable {P ε δ Z x : ℝ} {k : ℕ}

structure Tolerance (P ε δ Z : ℝ) (k : ℕ) : Prop where
  large : 2 < P
  logs : 4 ≤ log P
  eps : 0 ≤ ε
  small : ε < 1
  delta : 0 < δ
  tiny : δ ≤ 1/100
  gap : 100 * (k : ℝ) * ε ≤ δ
  scale : 1 ≤ P * ε
  upper : log Z ≤ (k:ℝ) * (1+ε) * log P
  narrow : Z * ((1+δ)/P)^k ≤ 101/100

namespace Tolerance
variable (t : Tolerance P ε δ Z k)

include t

theorem budget {a b y : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : (k:ℝ)*(P-1) ≤ a+b) (hi : (1-ε)*a ≤ P*y)
    (he : (1-ε)*a + (1+δ/2)*b ≤ P*(k:ℝ)*(1+ε)) :
    (k:ℝ)-1 < y := by
  have hp : 0 < P := by linarith [t.large]
  have he' := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr t.small.le)
  have hw := mul_le_mul_of_nonneg_left t.gap hp.le
  have hs := mul_le_mul_of_nonneg_left t.scale (Nat.cast_nonneg (α := ℝ) k)
  have hh : b < P/2 := by
    apply lt_of_mul_lt_mul_left _ t.delta.le
    linarith only [he,he',hw,hs,mul_nonneg t.eps hb,
      mul_pos hp t.delta,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) t.eps]
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [hi,he',hh,hw,hs,mul_le_mul_of_nonneg_left t.tiny hp.le,hp,
    mul_nonneg t.eps hb,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) t.eps]

theorem trace_low (x : V → ℝ) (hlo : ∀ i, 1-ε ≤ P*x i)
    (hhi : ∀ i, x i ≤ 1) (ht : (k:ℝ)*(P-1) ≤ ∑ i, (1-x i))
    (hh : ∑ i, x i * (-log (x i)) ≤ log Z) :
    (k:ℝ)-1 < ∑ i ∈ univ.filter (fun i => P*x i ≤ 1+δ), x i := by
  let I := univ.filter (fun i => P*x i ≤ 1+δ)
  let a := ∑ i ∈ I, (1-x i)
  let b := ∑ i ∈ Iᶜ, (1-x i)
  have hp : 0 < P := by linarith [t.large]
  have ha : 0 ≤ a := sum_nonneg (fun i _ => sub_nonneg.mpr (hhi i))
  have hb : 0 ≤ b := sum_nonneg (fun i _ => sub_nonneg.mpr (hhi i))
  refine t.budget ha hb (by rwa [show a+b = _ from sum_add_sum_compl I (fun i => 1-x i)]) ?_ ?_
  · dsimp only [a,I]
    rw [Finset.mul_sum,Finset.mul_sum]
    apply sum_le_sum
    intro i _
    have hx := hlo i
    have ht : 0 ≤ x i := nonneg_of_mul_nonneg_right (by linarith [t.small] : 0 ≤ P*x i) hp
    nlinarith [t.small]
  · have h1 : (1-ε)*a*log P ≤ ∑ i ∈ I, P * (x i * -log (x i)) := by
      unfold a
      rw [Finset.mul_sum,Finset.sum_mul]
      exact sum_le_sum fun i _ => near_chord t.large t.eps t.small (hlo i) (hhi i)
    have h2 : (1+δ/2)*b*log P ≤ ∑ i ∈ Iᶜ, P * (x i * -log (x i)) := by
      unfold b
      rw [Finset.mul_sum,Finset.sum_mul]
      apply sum_le_sum
      intro i hi
      have hi' : 1+δ < P*x i := by simpa [I] using hi
      exact far_chord t.large t.logs t.delta.le (by linarith [t.tiny]) hi'.le (hhi i)
    have hs := add_le_add h1 h2
    rw [sum_add_sum_compl,← Finset.mul_sum] at hs
    apply le_of_mul_le_mul_right _ (show 0 < log P by linarith [t.logs])
    linarith only [hs,mul_le_mul_of_nonneg_left (hh.trans t.upper) hp.le]

end Tolerance

end Reader
end ConnectedDS
