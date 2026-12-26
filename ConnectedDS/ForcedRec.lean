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
variable {I J F K : Type} [Fintype I] [DecidableEq I] [Fintype J] [Field K]

@[expose] def combination (W : Matrix I I K) (V : J → I → K) (R : J → K[X]) :=
  ∑ j, aeval W (R j) *ᵥ V j

variable {W : Matrix I I K} {V : J → I → K} {x : ℕ → I → K} {y : ℕ → J → K}

theorem expand_forced (h : ∀ n, x (n+1) = W *ᵥ x n + ∑ j, y n j • V j)
    (n : ℕ) : x n = W^n *ᵥ x 0 +
      combination W V (fun j => response (fun m => y m j) n) := by
  induction n with
  | zero => simp [combination,response]
  | succ n ih =>
    rw [h n,ih,Matrix.mulVec_add,Matrix.mulVec_mulVec,pow_succ',add_assoc]
    congr 1
    unfold combination
    rw [Matrix.mulVec_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    dsimp only
    rw [response,map_add,map_mul,aeval_X,aeval_C,
      Algebra.algebraMap_eq_smul_one,add_mulVec,smul_mulVec,one_mulVec,mulVec_mulVec]

theorem forced_identity {d : ℕ} (h : ∀ n, x (n+1) = W *ᵥ x n + ∑ j, y n j • V j)
    (r : Fin (d+1) → ℕ) (a : Fin (d+1) → K) :
    ∑ i, a i • x (r i) =
      aeval W (∑ i, a i • (X : K[X])^(r i)) *ᵥ x 0 +
        combination W V (fun j => ∑ i, a i • response (fun m => y m j) (r i)) := by
  simp only [combination,map_sum,map_smul,map_pow,aeval_X,Matrix.sum_mulVec,smul_mulVec]
  conv_rhs => rhs;rw [Finset.sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [expand_forced h,smul_add,combination,Finset.smul_sum]

theorem forced_dependence {d c : ℕ} {j : J}
    (h : ∀ n, x (n+1) = W *ᵥ x n + ∑ j, y n j • V j)
    (hy : y c j ≠ 0) {u : I → F} (hu : Chance.Few u d)
    (hx : ∀ n, ∃ g : F → K, x n = g ∘ u) :
    ∃ (p : K[X]) (R : J → K[X]), p.natDegree ≤ c+1+d ∧
      (∀ k, (R k).natDegree ≤ c+1+d) ∧ R j ≠ 0 ∧
      aeval W p *ᵥ x 0 + combination W V R = 0 := by
  choose g hg using hx
  let r (i : Fin (d+1)) := c+1+i.val
  obtain ⟨a,he,ha⟩ := dependence hu (fun i => g (r i))
  simp_rw [← hg] at he
  rw [forced_identity h r a] at he
  refine ⟨_,_,?_,?_,response_nonzero (y := fun m => y m j) hy ha,he⟩
  · apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_smul_le _ _).trans (by rw [natDegree_X_pow];unfold r;omega)
  · intro k
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_smul_le _ _).trans ((response_bound _ _).trans (by unfold r;omega))

end Krylov
end ConnectedDS
