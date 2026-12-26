module

public import ConnectedDS.Rare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Finset Function
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Chance
variable {I J D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype D] [Nonempty D] {m n : ℕ}

@[expose] def refresh (i : I) : Equiv.Perm ((I → D) × D) where
  toFun z := (update z.1 i z.2,z.1 i)
  invFun z := (update z.1 i z.2,z.1 i)
  left_inv z := by simp
  right_inv z := by simp

theorem mean_update (i : I) (f : (I → D) → ℝ) :
    mean f = mean fun x : I → D => mean fun d : D => f (update x i d) := by
  have h := mean_equiv (refresh (D := D) i) (fun z => f z.1)
  rw [mean_prod,mean_prod (fun z => f z.1)] at h
  simpa [refresh] using h.symm

theorem prob_update (i : I) (P : (I → D) → Prop) :
    prob P = mean fun x : I → D => prob fun d : D => P (update x i d) :=
  mean_update _ (fun z => flag (P z))

theorem rare_update (i : I) {P : (I → D) → Prop}
    (h : ∀ x, Rare (fun d => P (update x i d)) n) : Rare P n := by
  rw [Rare,prob_update i,← le_div_iff₀ (by positivity : (0:ℝ) < 2^n)]
  exact mean_le fun x => (h x).le

theorem prob_step (i : I) {P Q : (I → D) → Prop} {c : ℝ}
    (h : ∀ x, prob (fun d => Q (update x i d)) ≤ flag (P x) * c) :
    prob Q ≤ prob P * c := by
  rw [prob_update i]
  apply (mean_mono h).trans
  simp only [mul_comm _ c,mean_mul]
  exact le_rfl

theorem mean_restrict {e : J → I} (h : Injective e) (f : (J → D) → ℝ) :
    mean (fun x : I → D => f (x ∘ e)) = mean f := by
  let L := {i // i ∉ Set.range e}
  let g : J ⊕ L ≃ I := (Equiv.sumCongr (Equiv.ofInjective e h) (Equiv.refl L)).trans
    (Equiv.sumCompl (· ∈ Set.range e))
  let E : (I → D) ≃ (J → D) × (L → D) :=
    (g.symm.arrowCongr (Equiv.refl D)).trans (Equiv.sumArrowEquivProdArrow J L D)
  have hh := mean_equiv E (fun x => f x.1)
  rw [mean_prod (fun x => f x.1)] at hh
  simp only [mean_const] at hh
  exact hh

theorem prob_restrict {e : J → I} (h : Injective e) (P : (J → D) → Prop) :
    prob (fun x : I → D => P (x ∘ e)) = prob P :=
  mean_restrict h (fun x => flag (P x))

theorem rare_restrict {e : J → I} (h : Injective e) {P : (J → D) → Prop} (hp : Rare P n) :
    Rare (fun x : I → D => P (x ∘ e)) n := by rw [Rare,prob_restrict h];exact hp

theorem independent (S : Finset I) (P : I → D → Prop) :
    prob (fun x : I → D => ∀ i ∈ S, P i (x i)) = ∏ i ∈ S, prob (P i) := by
  induction S using Finset.induction_on with
  | empty => simp [prob,flag]
  | @insert i S hi ih =>
    rw [prod_insert hi,← ih,prob_update i]
    have he (x : I → D) : prob (fun d => ∀ j ∈ insert i S, P j (update x i d j)) =
        prob (P i) * flag (∀ j ∈ S, P j (x j)) := by
      have hh (d : D) : (∀ j ∈ insert i S, P j (update x i d j)) ↔
          P i d ∧ ∀ j ∈ S, P j (x j) := by
        rw [forall_mem_insert,update_self]
        have hn (j : I) (hj : j ∈ S) : j ≠ i := by rintro rfl;contradiction
        exact and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => by
          rw [update_of_ne (hn j hj)]
      by_cases h : ∀ j ∈ S, P j (x j)
      · rw [flag,ite_eq_left h,mul_one]
        congr 1
        funext d
        exact propext ((hh d).trans (and_iff_left h))
      · simp only [hh,flag,h,and_false,ite_false,mul_zero,prob,mean_const]
    simp_rw [he]
    rw [mean_mul]
    rfl

end Chance
end ConnectedDS
