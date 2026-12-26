module

public import ConnectedDS.FiberCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Chance
variable {Ω Γ I : Type} [Fintype Ω] [Fintype Γ]

@[expose] def mean (f : Ω → ℝ) := (∑ x, f x) / Fintype.card Ω
@[expose] def flag (p : Prop) : ℝ := if p then 1 else 0
@[expose] def prob (p : Ω → Prop) := mean fun x => flag (p x)

theorem mean_mono {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

theorem mean_add (f g : Ω → ℝ) :
    mean (fun x => f x + g x) = mean f + mean g := by
  rw [mean,mean,mean,sum_add_distrib,add_div]

theorem mean_sub (f g : Ω → ℝ) :
    mean (fun x => f x - g x) = mean f - mean g := by
  rw [mean,mean,mean,sum_sub_distrib,sub_div]

theorem mean_mul (c : ℝ) (f : Ω → ℝ) :
    mean (fun x => c * f x) = c * mean f := by rw [mean,mean,← mul_sum,mul_div_assoc]

theorem mean_sum (s : Finset I) (f : I → Ω → ℝ) :
    mean (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, mean (f i) := by
  simp only [mean,div_eq_mul_inv,← Finset.sum_mul]
  rw [Finset.sum_comm]

@[simp] theorem mean_const [Nonempty Ω] (c : ℝ) : mean (fun _ : Ω => c) = c := by
  rw [mean,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]

theorem mean_le [Nonempty Ω] {f : Ω → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) : mean f ≤ c :=
  (mean_mono (g := fun _ => c) h).trans_eq (mean_const c)

theorem mean_equiv (e : Ω ≃ Γ) (f : Γ → ℝ) :
    mean (fun x => f (e x)) = mean f := by
  rw [mean,mean,Equiv.sum_comp e,Fintype.card_congr e]

theorem mean_prod (f : Ω × Γ → ℝ) :
    mean f = mean fun x : Ω => mean fun y : Γ => f (x,y) := by
  simp only [mean,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,div_eq_mul_inv,← Finset.sum_mul]
  rw [mul_inv, mul_assoc,mul_comm (Fintype.card Γ : ℝ)⁻¹]

theorem prob_card (p : Ω → Prop) [DecidablePred p] :
    prob p = ((univ.filter p).card : ℝ) / Fintype.card Ω := by
  rw [prob,mean]
  congr 1
  rw [← sum_boole (p := p) (s := univ)]
  apply sum_congr rfl
  intro i _
  by_cases h : p i <;> simp [flag,h]

theorem prob_le_iff [Nonempty Ω] (p : Ω → Prop) [DecidablePred p] {c : ℝ} :
    prob p ≤ c ↔ ((univ.filter p).card : ℝ) ≤ c * Fintype.card Ω := by
  rw [prob_card,div_le_iff₀ (by positivity)]

theorem prob_nonneg (p : Ω → Prop) : 0 ≤ prob p := by rw [prob_card];positivity

theorem prob_le_one [Nonempty Ω] (p : Ω → Prop) : prob p ≤ 1 := by
  apply mean_le
  intro x
  unfold flag
  split <;> simp

theorem prob_mono {p q : Ω → Prop} (h : ∀ x, p x → q x) : prob p ≤ prob q := by
  apply mean_mono
  intro x
  simp only [flag]
  by_cases hp : p x
  · simp [hp,h x hp]
  · simp [hp];split <;> simp

theorem prob_or (p q : Ω → Prop) :
    prob (fun x => p x ∨ q x) ≤ prob p + prob q := by
  rw [prob,prob,prob,← mean_add]
  apply mean_mono
  intro x
  by_cases hp : p x <;> by_cases hq : q x <;> norm_num [flag,hp,hq]

theorem union (s : Finset I) (p : I → Ω → Prop) :
    prob (fun x => ∃ i ∈ s, p i x) ≤ ∑ i ∈ s, prob (p i) := by
  simp only [prob,← mean_sum]
  apply mean_mono
  intro x
  have hp (i : I) (_ : i ∈ s) : 0 ≤ flag (p i x) := by unfold flag;split <;> simp
  by_cases he : ∃ i ∈ s, p i x
  · obtain ⟨i,hi,hh⟩ := he
    have h : ∃ i ∈ s, p i x := ⟨i,hi,hh⟩
    simpa only [flag,ite_eq_left h,ite_eq_left hh] using
      single_le_sum (f := fun j => flag (p j x)) hp hi
  · simpa only [flag,ite_eq_right he] using sum_nonneg hp

end Chance
end ConnectedDS
