module

public import ConnectedDS.ProfileRank
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Polynomial Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

variable {I : Type} {p q : ℝ[X]} {n : ℕ}

theorem mult_pow (hp : p ≠ 0) (r : ℕ) (t : ℝ) :
    (p^r).rootMultiplicity t = r * p.rootMultiplicity t := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hp) hp),ih,Nat.succ_mul]

theorem mult_prod (s : Finset I) (p : I → ℝ[X]) (hp : ∀ i, p i ≠ 0) (t : ℝ) :
    (∏ i ∈ s, p i).rootMultiplicity t = ∑ i ∈ s, (p i).rootMultiplicity t := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,rootMultiplicity_mul
      (mul_ne_zero (hp i) (prod_ne_zero_iff.mpr (fun j _ => hp j))),ih]

theorem equal_of_mult_le (hp : p.Monic) (hq : q.Monic) (hs : p.Splits)
    (hd : q.natDegree = p.natDegree)
    (hm : ∀ t, p.rootMultiplicity t ≤ q.rootMultiplicity t) : q = p := by
  refine eq_of_monic_of_dvd_of_natDegree_le hp hq
    (hs.dvd_of_roots_le_roots hp.ne_zero ?_) hd.le
  apply Multiset.le_iff_count.mpr
  simpa only [count_roots] using hm

@[expose] def digits (f : Fin n → ℕ) := ∑ i, 2^i.val * f i

theorem digits_next (f : Fin (n+1) → ℕ) :
    digits f = f 0 + 2 * digits (f ∘ Fin.succ) := by
  simp only [digits,Fin.sum_univ_succ,Fin.val_zero,pow_zero,one_mul,Fin.val_succ,
    pow_succ',mul_assoc,Function.comp_apply,Finset.mul_sum]

theorem digits_unique {f g : Fin n → ℕ} (hf : ∀ i, f i ≤ 1) (hg : ∀ i, g i ≤ 1)
    (hd : digits f = digits g) : f = g := by
  induction n with
  | zero => exact funext (fun i => Fin.elim0 i)
  | succ n ih =>
    rw [digits_next,digits_next g] at hd
    have h0 := hf 0
    have h1 := hg 0
    have he := ih (f := f ∘ Fin.succ) (g := g ∘ Fin.succ)
      (fun i => hf _) (fun i => hg _) (by omega)
    funext i
    cases i using Fin.cases with
    | zero => omega
    | succ i => exact congrFun he i

end ConnectedDS
