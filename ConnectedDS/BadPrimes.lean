module

public import ConnectedDS.BadMarks
public import ConnectedDS.TestVectors
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Module
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Walks
variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℤ} {m H : ℕ}

theorem bad_primes (hs : Aᵀ = A) (hA : ∀ i j, |(A i j : ℝ)| ≤ 1)
    (hm : Fintype.card I ≤ m) (h : ∀ t : ZeroField, left A t ∅ ≤ H) :
    ∃ s : Finset ℕ, s.card ≤ cost m ∧
       ∀ (p : ℕ) [Fact p.Prime], p ∉ s → ∀ t : PrimeField p, left A t ∅ ≤ H := by
  obtain ⟨S,hc,hY,hg⟩ := choose_marks hm (by simp) h
  rw [card_empty,zero_add] at hc
  obtain ⟨s,hc',hp⟩ := bad_marks hs hA hm (fun v => hY _ v.2) hg
  exact ⟨s,hc',fun p _ hn t => (marks_bound (hp p hn) t).trans hc⟩

omit [DecidableEq I] in
theorem rank_zero {F : Type} [Field F] {S : Finset (I → ℤ)} :
    (∀ t : F, left A t S = 0) ↔ Detects F A (Subtype.val : ↥S → I → ℤ) :=
  detects_iff.symm

theorem finish {S : Finset (I → ℤ)} (hs : Aᵀ = A)
    (h : ∀ (p : ℕ) [Fact p.Prime], ∀ t : PrimeField p, left A t S = 0) :
    Generates (walk A (Subtype.val : ↥S → I → ℤ)) :=
  walk_test hs (fun p _ => detects_iff.mpr (h p))

end Walks
end ConnectedDS
