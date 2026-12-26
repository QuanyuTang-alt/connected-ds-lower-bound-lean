module

public import ConnectedDS.Escalation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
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

/-- A family of integer levels observed along independent draws. At every
history the high levels are confined to a small prefix-dependent set. -/
structure Trial (D E : Type) [Fintype D] (r u j d : ℕ) (R C : ℝ) where
  level : ℕ → (Fin r → D) → E → ℕ
  safe : ℕ → (Fin r → D) → Prop
  base : 4 ≤ R
  cap : 0 ≤ C
  start : ∀ x i, level u x i ≤ d
  few : ∀ l, u ≤ l → l ≤ r → ∀ x, safe l x →
    ∃ S : Finset E, (S.card:ℝ) ≤ C ∧ ∀ i, j ≤ level l x i → i ∈ S
  parent : ∀ k : Fin r, u ≤ k.val → ∀ x y,
    safe (k.val+1) (update x k y) → safe k.val x
  up : ∀ k : Fin r, u ≤ k.val → ∀ x i y,
    level (k.val+1) (update x k y) i ≤ level k.val x i + 1
  fails : ∀ k : Fin r, u ≤ k.val → ∀ x i, safe k.val x → j ≤ level k.val x i →
    prob (fun y => level k.val x i ≤ level (k.val+1) (update x k y) i) ≤ 1 / R^2

namespace Trial
variable {D E : Type} [Fintype D] [Nonempty D] {r u j d : ℕ} {R C : ℝ}
  (T : Trial D E r u j d R C) (S : Finset E)

@[expose] def wealth (l : ℕ) (x : Fin r → D) :=
  ∑ i ∈ S, credit R j (T.safe l x) (T.level l x i)
@[expose] def fees (l : ℕ) (x : Fin r → D) :=
  ∑ i ∈ S, flag (T.safe l x ∧ j ≤ T.level l x i)

omit [Nonempty D] in
theorem fees_le {l : ℕ} (hl : u ≤ l) (hr : l ≤ r) (x : Fin r → D) :
    T.fees S l x ≤ C := by
  by_cases hx : T.safe l x
  · obtain ⟨A,hc,ha⟩ := T.few l hl hr x hx
    apply le_trans _ hc
    have h : S.filter (fun i => T.safe l x ∧ j ≤ T.level l x i) ⊆ A :=
      fun i hi => ha i (mem_filter.mp hi).2.2
    rw [fees]
    apply le_trans _ (Nat.cast_le.mpr (card_le_card h))
    have he : (∑ i ∈ S, flag (T.safe l x ∧ j ≤ T.level l x i)) =
        ∑ _ ∈ S.filter (fun i => T.safe l x ∧ j ≤ T.level l x i), (1:ℝ) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases hh : T.safe l x ∧ j ≤ T.level l x i <;> simp only [flag,hh,ite_false]
    rw [he]
    simp
  · simpa [fees,flag,hx] using T.cap

omit [Nonempty D] in
theorem wealth_start (hu : u ≤ r) (x : Fin r → D) :
    T.wealth S u x ≤ C * R^d := by
  have hr := T.base
  apply le_trans _ (mul_le_mul_of_nonneg_right (T.fees_le S le_rfl hu x) (by positivity))
  rw [wealth,fees,sum_mul]
  apply sum_le_sum
  intro i _
  unfold credit flag
  split
  · rw [one_mul]
    exact pow_le_pow_right₀ (by linarith) ((Nat.sub_le _ _).trans (T.start x i))
  · simp

theorem conditional (k : Fin r) (hk : u ≤ k.val) (x : Fin r → D) :
    mean (fun y => T.wealth S (k.val+1) (update x k y)) ≤ C + (2/R)*T.wealth S k.val x := by
  have h (i : E) := credit_mean T.base j (T.level k.val x i) (T.safe k.val x)
    (fun y => T.safe (k.val+1) (update x k y))
    (fun y => T.level (k.val+1) (update x k y) i)
    (T.parent k hk x) (T.up k hk x i) (T.fails k hk x i)
  have hs := sum_le_sum (s := S) (fun i _ => h i)
  simp only [prob,sum_add_distrib,← mean_sum,← mul_sum] at hs
  exact hs.trans (add_le_add (mean_le (fun y => T.fees_le S (by omega)
    (Nat.succ_le_of_lt k.isLt) (update x k y))) le_rfl)

theorem step (k : Fin r) (hk : u ≤ k.val) :
    mean (T.wealth S (k.val+1)) ≤ C + (2/R)*mean (T.wealth S k.val) := by
  rw [mean_update k (T.wealth S (k.val+1))]
  exact (mean_mono (T.conditional S k hk)).trans_eq (by rw [mean_add,mean_const,mean_mul])

end Trial
end Chance
end ConnectedDS
