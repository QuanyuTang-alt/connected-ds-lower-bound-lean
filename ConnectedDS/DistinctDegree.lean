module

public import ConnectedDS.FewPowers
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Finset Polynomial Module
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Krylov
open Chance
variable {I F K : Type} [Field F] [Field K] {d c : ℕ}

omit [Field F] in
/-- Any sequence of pointwise functions of an input with at most d values is
linearly dependent within d+1 terms, regardless of the size of the field. -/
theorem dependence {u : I → F} (hu : Few u d) (v : Fin (d+1) → F → K) :
    ∃ a : Fin (d+1) → K, (∑ i, a i • (v i ∘ u)) = 0 ∧ ∃ i, a i ≠ 0 := by
  obtain ⟨T,hT,ht⟩ := hu
  let w : Fin (d+1) → ↥T → K := fun i t => v i t.val
  have hn : ¬LinearIndependent K w := by
    intro h
    have hh := h.fintype_card_le_finrank
    rw [finrank_pi,Fintype.card_coe,Fintype.card_fin] at hh
    omega
  obtain ⟨a,he,ha⟩ := Fintype.not_linearIndependent_iff.mp hn
  refine ⟨a,funext fun j => ?_,ha⟩
  simpa [Finset.sum_apply,w] using congrFun he ⟨u j,ht j⟩

theorem top_coefficient {p : Fin (d+1) → K[X]}
    (hm : StrictMono (fun i => (p i).natDegree)) (hp : ∀ i, p i ≠ 0)
    {a : Fin (d+1) → K} (ha : ∃ i, a i ≠ 0) :
    (∑ i, a i • p i) ≠ 0 := by
  let T := univ.filter (fun i => a i ≠ 0)
  have ht : T.Nonempty := by obtain ⟨i,hi⟩ := ha;exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let i := T.max' ht
  have hi : a i ≠ 0 := (mem_filter.mp (T.max'_mem ht)).2
  intro he
  have hc := congrArg (fun q : K[X] => q.coeff (p i).natDegree) he
  rw [Polynomial.finsetSum_coeff,coeff_zero,sum_eq_single_of_mem i (mem_univ _)] at hc
  · rw [AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul] at hc
    exact mul_ne_zero hi (leadingCoeff_ne_zero.mpr (hp i)) hc
  intro j _ hj
  by_cases hz : a j = 0
  · simp [hz]
  have hj' : j ≤ i := T.le_max' j (mem_filter.mpr ⟨mem_univ _,hz⟩)
  rw [AddMonoidAlgebra.coeff_smul_apply,coeff_eq_zero_of_natDegree_lt (hm (lt_of_le_of_ne hj' hj)),smul_zero]

@[expose] def response (y : ℕ → K) : ℕ → K[X]
  | 0 => 0
  | n+1 => X * response y n + C (y n)

theorem response_bound (y : ℕ → K) (n : ℕ) : (response y n).natDegree ≤ n := by
  induction n with
  | zero => simp [response]
  | succ n ih =>
    rw [response]
    apply (natDegree_add_le _ _).trans
    apply max_le
    · exact natDegree_mul_le.trans (by rw [natDegree_X];omega)
    · simp

theorem response_grows {y : ℕ → K} (h : y c ≠ 0) (i : ℕ) :
    response y (c+1+i) ≠ 0 ∧
    (response y (c+1+i)).natDegree = (response y (c+1)).natDegree + i := by
  induction i with
  | zero =>
    refine ⟨fun hh => h ?_,rfl⟩
    have := congrArg (fun p : K[X] => p.coeff 0) hh
    simpa [response] using this
  | succ i ih =>
    have hg : (response y (c+1+i+1)).natDegree = (response y (c+1+i)).natDegree + 1 := by
      rw [response,natDegree_add_eq_left_of_natDegree_lt,natDegree_X_mul ih.1]
      simp [natDegree_X_mul ih.1]
    rw [← Nat.add_assoc (c+1) i 1]
    exact ⟨fun hz => by rw [hz,natDegree_zero] at hg;omega,by rw [hg,ih.2];omega⟩

theorem response_nonzero {y : ℕ → K} (h : y c ≠ 0)
    {a : Fin (d+1) → K} (ha : ∃ i, a i ≠ 0) :
    (∑ i : Fin (d+1), a i • response y (c+1+i.val)) ≠ 0 := by
  apply top_coefficient _ (fun i => (response_grows h i.val).1) ha
  intro i j hij
  dsimp only
  rw [(response_grows h i.val).2,(response_grows h j.val).2]
  exact Nat.add_lt_add_left hij _

end Krylov
end ConnectedDS
