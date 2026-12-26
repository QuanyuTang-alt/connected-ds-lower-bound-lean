module

public import ConnectedDS.SpectralTail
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

open Polynomial
variable {A B : Probe U K n T} {i j : K} {m r : ℕ} {t : ℝ}

@[expose] def loss (n T P : ℝ) (m : ℕ) := n * ((2*T/P)^(m+1)*8)

@[expose] def tolerance (n T P : ℝ) (m : ℕ) :=
  (4*n/P)^2 * (loss n T P m + loss n T P m)

namespace Probe
variable (A : Probe U K n T) (h : Middle n T P t)

theorem vec_abs (k : U) (i : K) : |A.r.E.vec k (A.v i)| ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs,one_pow]
  exact (coord_le _ _).trans_eq (A.r.E.unit _)

include h

theorem den_abs : |A.den t| ≤ 4*n/P := by
  have ht := h.tpos
  have hp := h.pos
  have hn := h.npos
  rw [den,peak,← div_self ht.ne',← sub_div,abs_div,abs_of_pos ht,
    div_le_div_iff₀ ht hp]
  linarith [mul_le_mul_of_nonneg_left h.low hn.le,
    mul_le_mul_of_nonneg_right (A.r.away h A.r.o).2 hp.le]

theorem term_abs (m : ℕ) (i j : K) (k : U) (hk : k ≠ A.r.o) :
    |A.term t m i j k| ≤ (2*T/P)^(m+1)*8 := by
  have ht := h.tpos
  have hp := h.pos
  have ht' := (abs_nonneg _).trans (A.r.small k hk)
  have hu : |A.r.E.val k / t| ≤ 2*T/P := by
    rw [abs_div,abs_of_pos ht,div_le_div_iff₀ ht hp]
    linarith [mul_le_mul_of_nonneg_left h.low ht',mul_le_mul_of_nonneg_right (A.r.small k hk) hp.le]
  have hw : |t / (t-A.r.E.val k)| ≤ 8 := by
    rw [abs_div,abs_of_pos ht,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr (A.r.regular h _)))]
    linarith [h.high,(A.r.away h k).1]
  simp only [term,abs_mul,abs_pow]
  have hh := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hu (m+1)) hw (abs_nonneg _) (by positivity)
  exact (mul_le_of_le_one_right (by positivity) (A.vec_abs k j)).trans
    ((mul_le_of_le_one_right (by positivity) (A.vec_abs k i)).trans hh)

theorem tail_abs (hT : 0 ≤ T) (m : ℕ) (i j : K) :
    |A.tail t m i j| ≤ loss n T P m := by
  have hp := h.pos
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum (fun k hk => A.term_abs h m i j k (mem_erase.mp hk).1)).trans ?_
  rw [sum_const,nsmul_eq_mul,loss]
  exact mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast card_le_univ _) A.r.order)
    (by positivity)

end Probe

end Reader
end ConnectedDS
