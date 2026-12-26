module

public import ConnectedDS.PathSimple
public import ConnectedDS.Digits
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Polynomial Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Multiplex
variable {I : Type} [Fintype I] {p q : I → ℝ[X]} {k : ℕ}

/-- Replications encode the presence of a simple root as one binary
digit. The common multiplier exceeds the disturbance of a join. -/
@[expose] def copies (k : ℕ) (i : I) := (3*k+1) * 2^(Fintype.equivFin I i).val

theorem copies_pos (k : ℕ) (i : I) : 0 < copies k i := by unfold copies; positivity

@[expose] def code (k : ℕ) (p : I → ℝ[X]) := ∏ i, p i ^ copies k i

theorem monic (hp : ∀ i, SimpleFactor (p i)) : (code k p).Monic :=
  monic_prod_of_monic _ _ (fun i _ => (hp i).monic.pow _)

theorem splits (hp : ∀ i, SimpleFactor (p i)) : (code k p).Splits :=
  Splits.prod (fun i _ => (hp i).splits.pow _)

theorem degree_eq (hp : ∀ i, SimpleFactor (p i)) (hq : ∀ i, SimpleFactor (q i))
    (hd : ∀ i, (p i).natDegree = (q i).natDegree) :
    (code k p).natDegree = (code k q).natDegree := by
  unfold code
  rw [natDegree_prod_of_monic _ _ (fun i _ => (hp i).monic.pow _),
      natDegree_prod_of_monic _ _ (fun i _ => (hq i).monic.pow _)]
  simp only [natDegree_pow,hd]

@[expose] def signals (p : I → ℝ[X]) (t : ℝ) (i : Fin (Fintype.card I)) :=
  (p ((Fintype.equivFin I).symm i)).rootMultiplicity t

theorem mult_code (hp : ∀ i, SimpleFactor (p i)) (k : ℕ) (t : ℝ) :
    (code k p).rootMultiplicity t = (3*k+1) * digits (signals p t) := by
  rw [code,mult_prod _ _ (fun i => pow_ne_zero _ (hp i).monic.ne_zero),digits,mul_sum]
  refine Fintype.sum_equiv (Fintype.equivFin I) _ _ (fun i => ?_)
  rw [mult_pow (hp i).monic.ne_zero,copies,signals,Equiv.symm_apply_apply,mul_assoc]

theorem decode (hp : ∀ i, SimpleFactor (p i)) (hq : ∀ i, SimpleFactor (q i))
    (hd : ∀ i, (p i).natDegree = (q i).natDegree)
    (hm : ∀ t, (code k q).rootMultiplicity t ≤ (code k p).rootMultiplicity t + 3*k) :
    p = q := by
  have he : code k p = code k q := by
    apply equal_of_mult_le (monic hq) (monic hp) (splits hq) (degree_eq hp hq hd)
    intro t
    specialize hm t
    rw [mult_code hp,mult_code hq] at hm ⊢
    apply Nat.mul_le_mul_left
    by_contra! hh
    have hh' := Nat.mul_le_mul_left (3*k+1) hh
    rw [Nat.mul_succ] at hh'
    omega
  have hs (t : ℝ) : signals p t = signals q t := by
    have hl := congrArg (rootMultiplicity t) he
    rw [mult_code hp,mult_code hq] at hl
    exact digits_unique (fun i => (hp _).mult t) (fun i => (hq _).mult t)
      (Nat.eq_of_mul_eq_mul_left (by omega) hl)
  funext i
  refine equal_of_mult_le (hq i).monic (hp i).monic (hq i).splits (hd i) (fun t => ?_)
  have ht := congrFun (hs t) (Fintype.equivFin I i)
  simp only [signals,Equiv.symm_apply_apply] at ht
  exact ht.ge

end Multiplex
end ConnectedDS
