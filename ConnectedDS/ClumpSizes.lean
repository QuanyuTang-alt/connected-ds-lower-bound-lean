module

public import ConnectedDS.OnePort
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

variable {U H : Type} [Fintype U] [DecidableEq U] [Fintype H] [DecidableEq H]
    {s : H → ℕ} {B : Matrix U U ℝ} {A : Matrix U H ℝ}

variable {P ρ n : ℝ} {o : I} {w : H → I} {p : H → ℕ} {D : Frame (plug s B A) I}

variable {F : Matrix V J ℝ} {Z ε δ : ℝ}

/-- Numerical margins used in the comparison argument. -/
structure Limits (n P ε δ ρ Z : ℝ) (k : ℕ) : Prop extends Tolerance P ε δ Z k where
  high : 10000*P ≤ n
  cover : 10000000*P^2 ≤ ε*n^2
  rare : ε*n ≤ δ*P
  growth : 0 < ρ
  thin : ρ ≤ 1/10000
  little : 1000*(k:ℝ)*ρ < 1
  count : 1000*(k:ℝ) < P
  slack : 100*((k:ℝ)+1)*δ ≤ ρ

namespace Limits
variable {k : ℕ} (t : Limits n P ε δ ρ Z k)
include t

theorem pos : 0 < P := by linarith [t.large]
theorem eps_le : ε ≤ δ := by
  apply le_of_mul_le_mul_right _ t.pos
  linarith [t.rare,mul_le_mul_of_nonneg_left t.high t.eps,mul_nonneg t.eps t.pos.le]
theorem delta_le : δ ≤ ρ := by
  linarith [t.slack,t.delta,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) t.delta.le]

theorem up {z x : ℝ} (hz : 0 ≤ z) (h1 : z*x = 1) (hb : 1-ε ≤ P*x) :
    z ≤ (1+2*ε)*P := by
  have hr : (1-ε)*z ≤ P := by
    have he := mul_le_mul_of_nonneg_left hb hz
    linarith [congrArg (P * ·) h1]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr t.small)
  have hh : 1 ≤ (1-ε)*(1+2*ε) := by nlinarith [t.eps,t.eps_le,t.tiny]
  linarith [mul_le_mul_of_nonneg_right hh t.pos.le]

end Limits

theorem total_to_lower (t : Limits n P ε δ ρ Z (Fintype.card H))
    (hs : (Fintype.card H:ℝ)*P ≤ ∑ i, (s i:ℝ))
    (hu : ∀ i, (s i:ℝ) ≤ (1+2*ε)*P) (i : H) :
    (1-δ)*P ≤ (s i:ℝ) := by
  let L := (1+2*ε)*P
  have he : L - s i ≤ ∑ j, (L-s j) :=
    single_le_sum (fun j _ => sub_nonneg.mpr (hu j)) (mem_univ _)
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at he
  unfold L at he
  linarith [mul_le_mul_of_nonneg_right t.gap t.pos.le,mul_nonneg t.eps t.pos.le,
    mul_nonneg t.delta.le t.pos.le]

theorem sharp_square {E : Frame M I} (a : Binary M) (g : Bounded E o P ε)
    (h : Support M F Z) (i : V) :
    deg M i ≤ (P+ε*P/8)^2*gram F i i + E.val o ^ 2 * E.vec o i ^ 2 := by
  rw [← a.degree,← sq_total,E.square]
  apply h.major_diag E i o (fun k => E.val k ^ 2) (sq_nonneg _) (sq_nonneg _)
  · intro k hk;simp [hk]
  intro k
  split_ifs with hk
  · rw [hk];linarith [sq_nonneg (P+ε*P/8)]
  rw [add_zero]
  exact sq_le_sq' (by linarith [g.lower k,g.pos,mul_nonneg g.eps g.pos.le]) (g.upper k hk)

end Reader
end ConnectedDS
