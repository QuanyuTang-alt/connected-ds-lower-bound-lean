module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Polynomial Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Reader

structure Nodes (x : Fin 51 → ℝ) (d : ℝ) : Prop where
  pos : 0 < d
  size : ∀ i, |x i| ≤ 2
  gap : ∀ i j, i ≠ j → d ≤ |x i - x j|

namespace Nodes
variable {x : Fin 51 → ℝ} {d A z : ℝ} {q : ℝ[X]}

theorem inj (h : Nodes x d) : Function.Injective x := by
  intro i j he
  by_contra hn
  have hh := h.gap i j hn
  rw [he,sub_self,abs_zero] at hh
  exact h.pos.not_ge hh

theorem formula (h : Nodes x d) (hq : q.natDegree ≤ 50) :
    q = ∑ i, C (q.eval (x i)) * Lagrange.basis univ x i := by
  rw [← Lagrange.interpolate_apply]
  apply Lagrange.eq_interpolate h.inj.injOn
  rw [card_univ,Fintype.card_fin]
  exact degree_le_natDegree.trans_lt (by exact_mod_cast show q.natDegree < 51 from Nat.lt_succ_of_le hq)

theorem spread (h : Nodes x d) (hz : ∀ i, |z-x i| ≤ 2000*d) (i : Fin 51) :
    |(Lagrange.basis univ x i).eval z| ≤ (2000:ℝ)^50 := by
  rw [Lagrange.basis,eval_prod,Finset.abs_prod]
  have he : (univ.erase i).card = 50 := by simp
  refine (prod_le_prod₀ (g := fun _ => (2000:ℝ)) (fun _ _ => abs_nonneg _) ?_).trans_eq
    (by rw [Finset.prod_const,he])
  intro j hj
  have hd := h.gap i j (mem_erase.mp hj).1.symm
  rw [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X,eval_C,abs_mul,abs_inv,
    inv_mul_le_iff₀ (h.pos.trans_le hd)]
  linarith [hz j]

theorem value_bound (h : Nodes x d) (hz : ∀ i, |z-x i| ≤ 2000*d)
    (hq : q.natDegree ≤ 50) (ha : ∀ i, |q.eval (x i)| ≤ A) :
    |q.eval z| ≤ 51*2000^50*A := by
  have ha' := (abs_nonneg _).trans (ha 0)
  conv_lhs => rw [h.formula hq]
  rw [eval_finsetSum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum (g := fun _ => A * 2000^50) ?_).trans_eq ?_
  · intro i _
    rw [eval_mul,eval_C,abs_mul]
    exact mul_le_mul (ha i) (h.spread hz _) (abs_nonneg _) ha'
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem factor {a b : ℝ} (hd : 0 < d) (hh : d ≤ |a-b|) (hb : |b| ≤ 2)
    (hm : ∀ k, |q.coeff k| ≤ A) (k : ℕ) :
    |(Lagrange.basisDivisor a b * q).coeff k| ≤ 3/d*A := by
  have ha := (abs_nonneg _).trans (hm 0)
  have hx : |(X*q).coeff k| ≤ A := by
    cases k with
    | zero => simpa using ha
    | succ n => rw [coeff_X_mul]; exact hm _
  rw [Lagrange.basisDivisor,mul_assoc,coeff_C_mul,sub_mul,coeff_sub,coeff_C_mul,
    abs_mul,abs_inv,div_mul_eq_mul_div,div_eq_inv_mul]
  refine mul_le_mul (inv_anti₀ hd hh) ?_ (abs_nonneg _) (by positivity)
  apply (abs_sub _ _).trans
  rw [abs_mul]
  linarith [mul_le_mul hb (hm k) (abs_nonneg _) (by norm_num)]

theorem product (h : Nodes x d) (i : Fin 51) (s : Finset (Fin 51)) (hi : i ∉ s) (k : ℕ) :
    |(∏ j ∈ s, Lagrange.basisDivisor (x i) (x j)).coeff k| ≤ (3/d)^s.card := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [prod_empty,card_empty,pow_zero,coeff_one]
    split <;> simp
  | @insert j s hj ih =>
    simp only [mem_insert,not_or] at hi
    rw [prod_insert hj,card_insert_of_notMem hj,pow_succ']
    exact factor h.pos (h.gap i j hi.1) (h.size j) (ih hi.2) k

theorem coeff_bound (h : Nodes x d) (hq : q.natDegree ≤ 50) (ha : ∀ i, |q.eval (x i)| ≤ A)
    (k : ℕ) : |q.coeff k| ≤ 51*(3/d)^50*A := by
  have ha' := (abs_nonneg _).trans (ha 0)
  conv_lhs => rw [h.formula hq]
  rw [finsetSum_coeff]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum (g := fun _ => A * (3/d)^50) ?_).trans_eq ?_
  · intro i _
    rw [coeff_C_mul,abs_mul]
    apply mul_le_mul (ha i) _ (abs_nonneg _) ha'
    simpa [Lagrange.basis] using
      h.product i (univ.erase i) (notMem_erase _ _) k
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

end Nodes

end Reader
end ConnectedDS
