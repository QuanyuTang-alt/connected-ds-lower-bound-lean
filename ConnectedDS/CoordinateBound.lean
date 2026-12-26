module

public import ConnectedDS.DenseTop
public import ConnectedDS.BandBound
public import ConnectedDS.Spread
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

variable {F : Matrix V J ℝ} {Z P ε δ n : ℝ} {D : Frame M I} {o : I}

namespace Bounded
variable (g : Bounded D o P ε) (h : Support M F Z)
  (d : DenseTop D o n) (a : Binary M)
include g h d a

theorem small_degree (hp : 10000*P ≤ n) {i : V} (hi : P * gram F i i ≤ 2) :
    deg M i ≤ 80 * P := by
  have hs := g.diag_lower h a i
  have he := g.diag_square h a i
  have h1 := mul_le_mul_of_nonneg_left hi g.pos.le
  have h2 : D.val o * D.vec o i ^2 ≤ 102/100 := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 g.top.le
  have h4 : deg M i ≤ 3*n/5 := by linarith [d.high,d.pos]
  linarith [d.aligned a i h4]

theorem small_top (hp : 10000*P ≤ n) (he : 10000000*P^2 ≤ ε*n^2)
    {i : V} (hi : P * gram F i i ≤ 2) :
    D.val o * D.vec o i ^ 2 ≤ ε/8 := by
  have hd := g.small_degree h d a hp hi
  have h1 := a.restrict_sq i (D.vec o) (9/n) (fun j =>
    (le_div_iff₀ d.pos).mpr (by rw [mul_comm];exact d.top_sq j a))
  rw [D.row_eq,mul_pow,← mul_div_assoc] at h1
  have h2 := (le_div_iff₀ d.pos).mp h1
  have h3 := pow_le_pow_left₀ (a.degree_ge i) hd 2
  have h4 := mul_le_mul_of_nonneg_right d.low
    (mul_nonneg (mul_nonneg g.top.le (sq_nonneg (D.vec o i))) d.pos.le)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos d.pos)
  linarith [sq_nonneg P]

theorem spread (hp : 10000*P ≤ n) (he : 10000000*P^2 ≤ ε*n^2)
    (ht : δ ≤ 1/100) : Spread M F P ε δ := by
  have aux (i : V) (hi : P * gram F i i ≤ 2) :
      ε*P*gram F i i ≤ 2*ε ∧ D.val o * D.vec o i ^ 2 ≤ ε/8 :=
    ⟨by linarith [mul_le_mul_of_nonneg_left hi g.eps],g.small_top h d a hp he hi⟩
  constructor
  · intro i
    by_cases hh : P * gram F i i ≤ 2
    · have ⟨h1,h2⟩ := aux i hh
      have hl := g.upper_diag h i
      rw [a.diag] at hl
      linarith [g.eps]
    linarith [g.eps]
  intro i j hi hj
  have ⟨h1,h2⟩ := aux i (by linarith)
  have ⟨h3,h4⟩ := aux j (by linarith)
  linarith [g.upper_pair h a i j,g.small]
end Bounded

end Reader
end ConnectedDS
