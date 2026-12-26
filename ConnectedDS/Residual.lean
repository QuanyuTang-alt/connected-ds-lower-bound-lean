module

public import ConnectedDS.Degrees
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

variable {n T : ℝ}

/-- All but one of the residual eigenvalues lie in a small interval about zero. -/
structure Residual (M : Matrix V V ℝ) (n T : ℝ) where
  binary : Binary M
  order : (Fintype.card V:ℝ) ≤ n
  E : Frame M V
  o : V
  top : n/4 ≤ E.val o
  bound : E.val o ≤ n
  small : ∀ k, k ≠ o → |E.val k| ≤ T

theorem mass_deg (M : Matrix V V ℝ) : massOf M = ∑ i, deg M i := by
  simp [massOf,deg,mulVec,dotProduct]

theorem Binary.frame_max (a : Binary M) (D : Frame M I) (k : I) :
    |D.val k| ≤ (Fintype.card V:ℝ) := by
  have hl : D.val k ^ 2 ≤ massOf M := by
    rw [a.mass_eq D]
    exact single_le_sum (fun _ _ => sq_nonneg _) (mem_univ _)
  have hu := sum_le_sum (s := univ) (fun i _ => a.degree_le i)
  rw [← mass_deg,sum_const,card_univ,nsmul_eq_mul,← sq] at hu
  exact le_of_sq_le_sq (by rw [sq_abs];exact hl.trans hu) (Nat.cast_nonneg _)

theorem one_large (D : Frame M I) (z : V → ℝ)
    (h : ∀ x, z ⬝ᵥ x = 0 → x ⬝ᵥ (M *ᵥ x) ≤ T*(x ⬝ᵥ x))
    {o : I} (ho : T < D.val o) {k : I} (hk : k ≠ o) : D.val k ≤ T := by
  have hh := D.count_above (of fun (_ : Unit) => z) T (fun x hx => h x (congrFun hx ()))
  rw [Fintype.card_unit,Finset.card_le_one] at hh
  exact le_of_not_gt fun he => hk (hh k (mem_filter.mpr ⟨mem_univ _,he⟩)
    o (mem_filter.mpr ⟨mem_univ _,ho⟩))

theorem residual_exists (a : Binary M) (hn : 0 < n)
    (hc : (Fintype.card V:ℝ) ≤ n) (hT : T ≤ n/4) (hm : n^2/3 ≤ massOf M)
    (z : V → ℝ)
    (h1 : ∀ x, -(T*(x ⬝ᵥ x)) ≤ x ⬝ᵥ (M *ᵥ x))
    (h2 : ∀ x, z ⬝ᵥ x = 0 → x ⬝ᵥ (M *ᵥ x) ≤ T*(x ⬝ᵥ x)) :
    Nonempty (Residual M n T) := by
  let D := canonical a.herm
  have he : n/4 * ((1 : V → ℝ) ⬝ᵥ 1) < massOf M := by
    rw [total_ones]
    nlinarith
  obtain ⟨o,ho⟩ := D.peak 1 he
  refine ⟨⟨a,hc,D,o,ho.le,((le_abs_self _).trans (a.frame_max D o)).trans hc,?_⟩⟩
  intro k hk
  have hh := h1 (D.vec k)
  rw [D.at_vec,D.unit,mul_one] at hh
  exact abs_le.mpr ⟨hh,one_large D z h2 (hT.trans_lt ho) hk⟩

end Reader
end ConnectedDS
