module

public import ConnectedDS.TestValue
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

variable {u s ξ a : ℝ} {θ : K → Option K → K → ℝ}

structure Directions (θ : K → Option K → K → ℝ) (u : ℝ) : Prop where
  pos : 1 ≤ u
  short : ∀ i b, b ≠ some i → ∀ j, j ≠ i → |θ i b j| ≤ 1
  other : ∀ i j k, k ≠ j → θ i (some j) k = θ i none k
  step : ∀ i j, j ≠ i → 1 ≤ u*|θ i (some j) j - θ i none j|

namespace Directions
variable {Q : Matrix K K ℝ}
    (w : Directions θ u) (h : Light A d)

theorem mult_abs (A B : Probe U K n T) (hw : Directions θ u) (i j : K) (hj : j ≠ i) :
    |multiplier A B i (θ i none) j| ≤ 2 := by
  rw [multiplier,abs_mul,abs_of_nonneg (add_nonneg (A.edge.ge ..) (B.edge.ge ..))]
  exact (mul_le_of_le_one_left (add_nonneg (A.edge.ge ..) (B.edge.ge ..))
    (hw.short i none (by simp) j hj)).trans (by linarith [A.edge.le i j,B.edge.le i j])

include w

theorem change_eq (A B : Probe U K n T) (Q : Matrix K K ℝ)
    (i j : K) (hj : j ≠ i) :
    combine Q i (multiplier A B i (θ i (some j))) -
    combine Q i (multiplier A B i (θ i none)) =
    (θ i (some j) j - θ i none j) * (A.atPorts i j+B.atPorts i j) * Q i j := by
  rw [combine,combine,add_sub_add_left_eq_sub,← sum_sub_distrib,
    sum_eq_single_of_mem j (mem_erase.mpr ⟨hj,mem_univ _⟩)]
  · simp only [multiplier]
    ring
  intro k _ hk
  rw [multiplier,multiplier,w.other i j k hk,sub_self]

include h

theorem entry (hall : ∀ i b, b ≠ some i →
    |combine Q i (multiplier A B i (θ i b))| ≤ a)
    (i j : K) (hj : j ≠ i) : |Q i j| ≤ 2*u*a := by
  have hc := (abs_sub _ _).trans (add_le_add (hall i (some j) (by simpa))
    (hall i none (by simp)))
  rw [w.change_eq A B Q i j hj,abs_mul,abs_mul,h.edges,
    abs_of_nonneg (add_nonneg zero_le_one (B.edge.ge ..))] at hc
  have hu : 0 ≤ u := zero_le_one.trans w.pos
  have hl := one_le_mul_of_one_le_of_one_le (w.step i j hj)
    (show 1 ≤ 1+B.atPorts i j by linarith [B.edge.ge i j])
  linarith [mul_le_mul_of_nonneg_left hc hu,mul_le_mul_of_nonneg_right hl (abs_nonneg (Q i j))]

theorem bound (ha : 0 ≤ a) (hall : ∀ i b, b ≠ some i →
    |combine Q i (multiplier A B i (θ i b))| ≤ a) :
    NormBound Q (5*((Fintype.card K:ℝ)+1)*u*a) := by
  have hu : 0 ≤ u := zero_le_one.trans w.pos
  have hf : 0 ≤ Fintype.card K * u * a := by positivity
  intro i j
  by_cases hj : j=i
  · subst j
    let c := multiplier A B i (θ i none)
    have hh : |∑ j ∈ univ.erase i, c j*Q i j| ≤ Fintype.card K * (2*(2*u*a)) := by
      apply (abs_sum_le_sum_abs _ _).trans
      refine (sum_le_sum (g := fun _ => 2*(2*u*a)) ?_).trans ?_
      · intro j hj
        have he := (mem_erase.mp hj).1
        rw [abs_mul]
        exact mul_le_mul (mult_abs A B w i j he) (w.entry h hall i j he) (abs_nonneg _) (by norm_num)
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ (univ.erase i)) (by positivity)
    have hu' : |combine Q i c - ∑ j ∈ univ.erase i, c j*Q i j| ≤
        a + Fintype.card K * (2*(2*u*a)) :=
      (abs_sub _ _).trans (add_le_add (hall i none (by simp)) hh)
    rw [combine,add_sub_cancel_right] at hu'
    linarith [mul_le_mul_of_nonneg_right w.pos ha]
  linarith [w.entry h hall i j hj,mul_nonneg hu ha]

end Directions

end Reader
end ConnectedDS
