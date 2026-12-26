module

public import ConnectedDS.Experiment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Finset Filter Real
open scoped Classical
noncomputable section
namespace ConnectedDS

variable {V W K Ω T : Type} [Fintype V] [Fintype W] [Fintype K] [Fintype Ω] [Nonempty Ω]
  {N m : ℕ} {A B : Finset (Marked V K)} {s : Sample Ω} {p : (K → Ω) → T}
  {Z : (K → Ω) → Marked W K}

@[expose] def bundleTrial (m : ℕ) (A B : Finset (Marked V K)) (s : Sample Ω)
    (p : (K → Ω) → T) (Z : (K → Ω) → Marked W K) (hn : Fintype.card V + Fintype.card W = N) :
    Experiment N where
  n := m
  V := V
  W := W
  K := K
  Ω := Ω
  T := T
  labels := Fintype.equivFinOfCardEq (by rw [Fintype.card_sum,hn])
  A := A
  B := B
  draw := s
  index := p
  attach := Z

theorem bundleTriald [dv : DecidableEq V] [dw : DecidableEq W] [dk : DecidableEq K]
    (hn : Fintype.card V + Fintype.card W = N)
    (hs : B ⊆ A) (hi : Marked.Irredundant B) (hg : ∀ P ∈ B, P.Generating)
    (hd : ∀ v, (Z v).DisjointMarks) (hc : ∀ v, (Z v).graph.Connected)
    (hm : ∀ v k, ((Z v).sets k).Nonempty)
    (hp : ∀ v, (Z v).Projects (s.subst v))
    (he : ∀ v w, p v = p w → ∀ᶠ t in atTop,
      ((Z v).common (s.subst v)).value t = ((Z w).common (s.subst w)).value t)
    (hr : ∀ v, ∀ P ∈ B, ∀ G : SimpleGraph (V ⊕ W),
      spectrum G = spectrum (P.attach (Z v)) →
      ∃ Q ∈ A, Nonempty (Q.attach (Z v) ≃g G)) :
    (bundleTrial m A B s p Z hn).Recognition := by
  cases Subsingleton.elim (Classical.typeDecidableEq V) dv
  cases Subsingleton.elim (Classical.typeDecidableEq W) dw
  cases Subsingleton.elim (Classical.typeDecidableEq K) dk
  exact ⟨hs,hi,hg,hd,hc,hm,hp,he,hr⟩

theorem estimated [Fintype T] {a b u : ℝ} (hn : Fintype.card V + Fintype.card W = N)
    (h1 : 1 ≤ m) (h2 : m ≤ N) (h3 : (N:ℝ) - m ≤ u*N/√(log N))
    (h4 : (2:ℝ)^((m.choose 2 : ℕ):ℝ) ≤ B.card)
    (h5 : (A.card:ℝ) ≤ exp (a*N)*B.card)
    (h6 : (Fintype.card T:ℝ) ≤ exp (b*N))
    (h7 : ∃ d H ε, s.Bound d H ∧ 0 ≤ ε ∧ Fintype.card K * ε ≤ exp (-1*N*√(log N)) ∧
       Sample.Separates K s (Fintype.card V) (Fintype.card W) d H ε) :
    (bundleTrial m A B s p Z hn).Estimates a b 1 u 0 := by
  refine ⟨h1,h2,h3,?_,h5,?_,h7⟩
  · simpa only [bundleTrial,zero_mul,sub_zero] using h4
  · exact le_trans (Nat.cast_le.mpr (card_le_univ (distinct univ p))) h6
end ConnectedDS
