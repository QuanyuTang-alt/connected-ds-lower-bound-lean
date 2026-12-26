module

public import ConnectedDS.KernelOperations
public import ConnectedDS.Iteration
public import ConnectedDS.Stage
import Mathlib.Tactic.Positivity

public section
open Filter Polynomial Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS
variable {K V W Ω : Type} [Fintype K] [DecidableEq K] [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W] [Fintype Ω] [Nonempty Ω]

omit [DecidableEq K] [DecidableEq V] in
theorem Marked.card_bound (A : Finset (Marked V K)) :
    A.card ≤ 2 ^ (Fintype.card V * (Fintype.card V + Fintype.card K)) := by
  let f := fun P : Marked V K => (P.graph.neighborSet, P.sets)
  have hi : Function.Injective f := by
    rintro ⟨G,S⟩ ⟨H,T⟩ h
    have he : S = T := congrArg Prod.snd h
    have hg : G = H := by
      ext i j
      have hh : G.neighborSet = H.neighborSet := congrArg Prod.fst h
      exact Set.ext_iff.mp (congrFun hh i) j
    rw [hg, he]
  rw [← card_image_of_injective A hi]
  refine (Finset.card_le_univ _).trans_eq ?_
  simp [Nat.mul_add, pow_add, pow_mul]

/-- A single draw provides a denominator and numerator for one mark. -/
structure Sample (Ω : Type) where
  a : Ω → ℤ[X]
  b : Ω → ℤ[X]
  nz : ∀ x, a x ≠ 0

namespace Sample

@[expose] def subst (s : Sample Ω) (w : K → Ω) : Substitution K where
  den := s.a ∘ w
  num := s.b ∘ w
  nz := fun i => s.nz (w i)

structure Bound (s : Sample Ω) (d : ℕ) (h : ℝ) : Prop where
  one : 1 ≤ h
  den : ∀ x, Fits (s.a x) d h
  num : ∀ x, Fits (s.b x) d h

omit [Fintype K] [DecidableEq K] [Fintype Ω] [Nonempty Ω] in
theorem Bound.subst {s : Sample Ω} {d : ℕ} {h : ℝ} (hb : s.Bound d h) (w : K → Ω) :
    (s.subst w).Bound d h := ⟨fun i => hb.den (w i), fun i => hb.num (w i)⟩

@[expose] def commonMass (L k : ℕ) (b : ℝ) :=
  2 * (((L : ℝ) + 1) ^ 2 * ((Nat.factorial L : ℝ) * 2 ^ L) * b ^ k)

@[expose] def codeMass (m L k : ℕ) (b : ℝ) :=
  (Nat.factorial (m + k) : ℝ) *
    (2 ^ m * (((k : ℝ) + 1) * commonMass L k b) ^ k)

/-- An explicit finite requirement on the one-coordinate distribution.
The coefficients are integral at every step, and the degree budget is
linear in the vertex count and in the substitution degree for fixed k. -/
@[expose] def Separates (K : Type) [Fintype K] (s : Sample Ω)
    (m L d : ℕ) (h ε : ℝ) : Prop :=
  let k := Fintype.card K
  StepBound K s.a s.b (2 ^ (m * (m + k)))
    (m + k * (L + k * d) + k * d) (codeMass m L k h * (2 * h) ^ k) ε

theorem expected_loss {s : Sample Ω} {d : ℕ} {h ε : ℝ}
    (hb : s.Bound d h) (hε : 0 ≤ ε)
    (sep : Separates K s (Fintype.card V) (Fintype.card W) d h ε)
    (A : Finset (Marked V K)) (P : Marked W K) (v : K → Ω) :
    ∑ w : K → Ω, (loss (distinct A (Marked.code (P.common (s.subst v))))
      (s.subst w).apply : ℝ) ≤
      Fintype.card (K → Ω) * (Fintype.card K * ε * A.card) := by
  let H := P.common (s.subst v)
  let S := distinct A (Marked.code H)
  have hh := zero_le_one.trans hb.one
  have hH := P.common_bound hh (hb.subst v)
  have hc : ∀ c ∈ S, ∀ I, Fits (c I)
      (Fintype.card V + Fintype.card K * (Fintype.card W + Fintype.card K * d))
      (codeMass (Fintype.card V) (Fintype.card W) (Fintype.card K) h) := by
    intro c hc I
    obtain ⟨X, _, rfl⟩ := mem_distinct.mp hc
    exact X.code_fits hH.num hH.den I
  have hs : S.card ≤ A.card := distinct_le _ _
  have hz : 1 ≤ 2 * h := hb.one.trans (by rw [two_mul]; exact le_add_of_nonneg_right hh)
  refine (iteration S (hs.trans (Marked.card_bound A)) hc hb.den hb.num
    (by unfold codeMass commonMass; positivity) hz hε sep).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs)
    (mul_nonneg (Nat.cast_nonneg _) hε)) (Nat.cast_nonneg _)

end Sample
end ConnectedDS
