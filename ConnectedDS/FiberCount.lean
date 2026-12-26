module

public import ConnectedDS.GraphCard
public import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

variable {α β γ : Type} {n b : ℕ}

theorem union_bound (s : Finset α) (f : α → Finset β)
    (h : ∀ a ∈ s, (f a).card * b ≤ n) : (s.biUnion f).card * b ≤ s.card * n := by
  apply (Nat.mul_le_mul_right b card_biUnion_le).trans
  rw [Finset.sum_mul,← smul_eq_mul,← sum_const]
  exact sum_le_sum h

theorem fiber_bound (s : Finset α) (t : Finset β) (f : α → β)
    (hf : ∀ a ∈ s, f a ∈ t) (h : ∀ c ∈ t, (s.filter fun a => f a = c).card ≤ n) :
    s.card ≤ t.card * n := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := t) hf,← smul_eq_mul,← sum_const]
  exact sum_le_sum h

theorem record_bound (s : Finset α) (t : Finset β) (f : α → β) (g : α → γ)
    (R : β → Finset γ) (hf : ∀ a ∈ s, f a ∈ t)
    (hg : ∀ a ∈ s, g a ∈ R (f a))
    (hi : ∀ a ∈ s, ∀ b ∈ s, f a = f b → g a = g b → a = b)
    (hc : ∀ c ∈ t, (R c).card ≤ n) : s.card ≤ t.card * n := by
  apply fiber_bound s t f hf
  intro c h
  refine le_trans (card_le_card_of_injOn g ?_ ?_) (hc c h)
  · intro a ha
    obtain ⟨hs,rfl⟩ := mem_filter.mp ha
    exact hg a hs
  · intro a ha b hb he
    obtain ⟨h1,h2⟩ := mem_filter.mp ha
    obtain ⟨h3,h4⟩ := mem_filter.mp hb
    exact hi a h1 b h3 (h2.trans h4.symm) he

theorem small_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ];omega

end ConnectedDS
