module

public import ConnectedDS.DistinctDegree
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Polynomial Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Krylov
variable {I F K : Type} [Fintype I] [DecidableEq I] [Field K]
  {d : ℕ} {W : Matrix I I K} {x : ℕ → I → K}

theorem unforced (h : ∀ n, x (n+1) = W *ᵥ x n) {u : I → F}
    (hu : Chance.Few u d) (hx : ∀ n, ∃ g : F → K, x n = g ∘ u) :
    ∃ p : K[X], p.natDegree ≤ d ∧ p ≠ 0 ∧ aeval W p *ᵥ x 0 = 0 := by
  choose g hg using hx
  obtain ⟨a,he,ha⟩ := dependence hu (fun i => g i.val)
  have hh (n : ℕ) : x n = W^n *ᵥ x 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [h n,ih,mulVec_mulVec,pow_succ']
  simp_rw [← hg] at he
  have he' := he
  conv at he => lhs;arg 2;ext i;rw [hh]
  refine ⟨∑ i : Fin (d+1), a i • (X : K[X])^i.val,?_,?_,?_⟩
  · apply natDegree_sum_le_of_forall_le
    exact fun i _ => (natDegree_smul_le _ _).trans (by rw [natDegree_X_pow];omega)
  · apply top_coefficient _ (fun i => pow_ne_zero _ X_ne_zero) ha
    intro i j hij
    simp only [natDegree_X_pow]
    exact hij
  · simp only [map_sum,map_smul,map_pow,aeval_X,Matrix.sum_mulVec,smul_mulVec]
    exact he

end Krylov
end ConnectedDS
