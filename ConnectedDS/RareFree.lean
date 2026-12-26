module

public import ConnectedDS.RareKrylov
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Polynomial Finset Module
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Krylov
open Chance Walks Patterns
variable {I J F : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Field F] {n b a d L Q : ℕ} {G : SimpleGraph I} {S : Finset J}

theorem rare_free [Fintype F] (hg : Uniform G a) (hf : Fintype.card F ≤ 2^L)
    (hi : Fintype.card I ≤ 2^L) (hb : b ≤ Fintype.card I)
    (hs : n+L*(d+1)+L*(d+1)*Fintype.card J + L*b + L*b + d*a ≤ Fintype.card I) :
    Rare (fun A : J → I → Bool =>
      ¬ Free (Walks.liftM F (G.adjMatrix ℤ)) (cols F A) d b) n := by
  let W := Walks.liftM F (G.adjMatrix ℤ)
  let T (P : F[X]) (R : J → F[X]) (x : I → F) (A : J → I → Bool) :=
    aeval W P *ᵥ x + combination W (cols F A) R = 0 ∧ ∃ j, R j ≠ 0
  let U (P : F[X]) (R : J → F[X]) (A : J → I → Bool) :=
    ∃ x, Sparse x b ∧ T P R x A
  let B (P : F[X]) (A : J → I → Bool) := ∃ R : J → F[X],
    (∀ j, (R j).natDegree ≤ d) ∧ U P R A
  apply Rare.mono (q := fun z => ∃ p : F[X], p.natDegree ≤ d ∧ B p z) (m := n) _ _ le_rfl
  · apply rare_poly hf B
    intro P _
    apply rare_polys hf (U P)
    intro R hR
    apply rare_sparse hf hi hb (T P R)
    intro x _
    by_cases h : ∃ j, R j ≠ 0
    · obtain ⟨j,hj⟩ := h
      apply (vary_one W P R x j).mono (fun _ h => h.1)
      have hh : nullity (aeval W (R j)) ≤ d*a :=
        (poly_bound hg _ hj).trans (Nat.mul_le_mul_right _ (hR j))
      have hr := rank_null (aeval W (R j))
      omega
    · exact Rare.false_of_exclusion (fun _ ha => h ha.2)
  · intro A h
    unfold Free at h
    push Not at h
    obtain ⟨P,R,hP,hR,hh⟩ := h
    exact ⟨P,hP,R,hR,hh⟩

structure Enough (n L Q a N r s : ℕ) : Prop where
  size_le : N ≤ 2^L
  low_le : Q+1 ≤ 2^L
  sparse : sep Q ≤ N
  sees : n+L+1 + L*(size Q+1) + L*(size Q*a) ≤ s
  free : n+L+1 + L*(order Q+1) + L*(order Q+1)*r +
    L*sep Q + L*sep Q + order Q*a ≤ N

theorem rare_strong (hg : Uniform G a)
    (h : Enough n L Q a (Fintype.card I) (Fintype.card J) S.card) :
    Rare (fun A : J → I → Bool => ¬ Strong (G.adjMatrix ℤ) (cols ℤ A) S Q) n := by
  let E (p : ℕ) [Fact p.Prime] (A : J → I → Bool) :=
    ¬ Sees (Walks.liftM (ZMod p) (G.adjMatrix ℤ)) (cols (ZMod p) A) S (size Q) ∨
    ¬ Free (Walks.liftM (ZMod p) (G.adjMatrix ℤ)) (cols (ZMod p) A) (order Q) (sep Q)
  have he (p : ℕ) [Fact p.Prime] (A : J → I → Bool) :
      (fun j => liftV (ZMod p) (cols ℤ A j)) = cols (ZMod p) A :=
    funext (fun j => lift_bits (A j))
  refine rare_cover (range (Q+1)) (by rw [card_range];exact h.low_le)
    (fun p A => ∃ _ : Fact p.Prime, E p A) ?_ ?_
  · intro A hn
    by_contra! hb
    apply hn
    constructor
    · intro p hp hp'
      rw [he]
      exact fun P hP hP' x hx hv => by
        by_contra! he'
        exact hb p (mem_range.mpr (Nat.lt_succ_of_le hp')) hp
          (.inl (fun hg' => he' (hg' _ hP hP' _ hx hv)))
    · intro p hp hp'
      rw [he]
      by_contra he'
      exact hb p (mem_range.mpr (Nat.lt_succ_of_le hp')) hp (.inr he')
  · intro p hp
    by_cases hv : Fact p.Prime
    · have hp' : Fintype.card (ZMod p) ≤ 2^L := by
        rw [ZMod.card]
        exact (mem_range.mp hp).le.trans h.low_le
      exact ((rare_sees hg hp' h.sees).or
        (rare_free hg hp' h.size_le h.sparse h.free)).mono (fun _ h => h.choose_spec) le_rfl
    · exact Rare.false_of_exclusion (fun _ he => hv he.choose)

end Krylov
end ConnectedDS
