module

public import ConnectedDS.Chance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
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
variable {Ω Γ I : Type} [Fintype Ω] [Fintype Γ] {p q : Ω → Prop} {m n : ℕ}

@[expose] def Rare (p : Ω → Prop) (n : ℕ) := prob p * 2^n ≤ 1

theorem rare_iff [Nonempty Ω] [DecidablePred p] :
    Rare p n ↔ (univ.filter p).card * 2^n ≤ Fintype.card Ω := by
  rw [Rare,prob_card,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast Iff.rfl

theorem Rare.le (h : Rare p n) : prob p ≤ 1 / 2^n :=
  (le_div_iff₀ (by positivity)).mpr h

theorem Rare.mono (h : Rare q m) (hp : ∀ x, p x → q x) (hn : n ≤ m) : Rare p n :=
  (mul_le_mul (prob_mono hp) (pow_le_pow_right₀ (by norm_num) hn)
    (by positivity) (prob_nonneg q)).trans h

theorem rare_union {P : I → Ω → Prop} (S : Finset I) (hs : S.card ≤ 2^m)
    (h : ∀ i ∈ S, Rare (P i) (n+m)) : Rare (fun x => ∃ i ∈ S, P i x) n := by
  have he : (S.card : ℝ) ≤ 2^m := by exact_mod_cast hs
  have hh := (union S P).trans (sum_le_sum (fun i hi => (h i hi).le))
  rw [sum_const,nsmul_eq_mul] at hh
  apply (mul_le_mul_of_nonneg_right hh (show (0:ℝ) ≤ 2^n by positivity)).trans
  rw [pow_add]
  field_simp
  exact he

theorem rare_cover (S : Finset I) (hs : S.card ≤ 2^m)
    (P : I → Ω → Prop) (hp : ∀ x, p x → ∃ i ∈ S, P i x)
    (h : ∀ i ∈ S, Rare (P i) (n+m)) : Rare p n :=
  (rare_union S hs h).mono hp le_rfl

theorem Rare.false_of_exclusion (h : ∀ x, ¬p x) : Rare p n := by
  simp [Rare,prob_card,h]

theorem Rare.or (hp : Rare p (n+1)) (hq : Rare q (n+1)) :
    Rare (fun x => p x ∨ q x) n := by
  unfold Rare at *
  rw [pow_succ] at hp hq
  apply (mul_le_mul_of_nonneg_right (prob_or _ _) (by positivity)).trans
  linarith

theorem prob_equiv (e : Ω ≃ Γ) (p : Γ → Prop) :
    prob (fun x => p (e x)) = prob p := mean_equiv e (fun x => flag (p x))

theorem prob_prod (p : Ω × Γ → Prop) :
    prob p = mean fun x : Ω => prob fun y : Γ => p (x,y) := mean_prod _

theorem Rare.fiber [Nonempty Ω] {p : Ω × Γ → Prop}
    (h : ∀ x : Ω, Rare (fun y : Γ => p (x,y)) n) : Rare p n := by
  rw [Rare,prob_prod,← le_div_iff₀ (by positivity : (0:ℝ) < 2^n)]
  exact mean_le fun x => (h x).le

theorem rare_iff_equiv (e : Ω ≃ Γ) (p : Γ → Prop) :
    Rare (fun x => p (e x)) n ↔ Rare p n := by rw [Rare,Rare,prob_equiv]

end Chance
end ConnectedDS
