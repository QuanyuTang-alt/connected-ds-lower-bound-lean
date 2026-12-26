module

public import ConnectedDS.PoleOutput
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

public section
open Module Polynomial Finset
open scoped Classical
noncomputable section
namespace ConnectedDS
variable {α β K : Type} [Fintype α] [Fintype β] [Fintype K]

theorem card_distinct {A B : Type} {T : Finset A} {f : A → B}
    (h : Set.InjOn f T) : (distinct T f).card = T.card := card_image_of_injOn h

/-- The first sample determines the poles, the second the affine
parameter. The combined denominator is independent of the second. -/
@[expose] def poleSample (P : α → Pole) (z : β → ℤ) : Sample (α × β) where
  a := fun u => (P u.1).den
  b := fun u => (P u.1).num (z u.2)
  nz := fun u => (P u.1).den_ne

omit [Fintype α] [Fintype β] in
theorem poleSample_bound {P : α → Pole} {z : β → ℤ} {e : ℕ} {k Z : ℝ}
    (hp : ∀ i, (P i).Bound e k) (hk : 1 ≤ k)
    (hz : ∀ j, |(z j : ℝ)| ≤ Z) (hZ : 0 ≤ Z) :
    (poleSample P z).Bound e (k + Z*k) := by
  have hl : k ≤ k + Z*k := le_add_of_nonneg_right (mul_nonneg hZ (zero_le_one.trans hk))
  refine ⟨hk.trans hl, fun u => (hp u.1).den.mono le_rfl hl, ?_⟩
  intro u
  have hc : Fits (C (z u.2)) 0 Z := ⟨by simp, by rw [mass_C]; exact hz u.2⟩
  exact (hp u.1).con.add (by simpa using hc.mul (hp u.1).slope)

/-- Dimension of the rational coefficient space for one step. -/
@[expose] def pairDimension (k d : ℕ) := (2^k + 2^k) * (d+1)

/-- Separation by one rational-function substitution, with all finite
error terms explicit. -/
theorem pole_step {P : α → Pole} {z : β → ℤ} {m d e p a b L : ℕ} [Fact p.Prime]
    {k h ε ρ : ℝ}
    (hz : Function.Injective z) (hp : ∀ i, (P i).Bound e k)
    (hc : m < b ^ a)
    (hb : AffineBudget m (pairDimension (Fintype.card K) d * (a*b)) L
      (Fintype.card β) (2 * (k*h)) ε)
    (hd : RareDivisors (fun i => (P i).D) p d ρ) :
    StepBound K (poleSample P z).a (poleSample P z).b m d h
      (((2^Fintype.card K + 2^Fintype.card K : ℕ) : ℝ) * (p : ℝ)^a * ρ + 2*ε) := by
  intro S hs hu
  let I := Finset K
  let T := distinct S (PairSpace.pack d)
  have ht : T.card = S.card := by
    exact card_distinct (PairSpace.pack_injOn S hu)
  let g := fun i j => (P i).read (I := I) (d := d) (z j)
  let U := fun i => (P i).container I d
  have hi : Function.Injective (fun j => (z j : ℚ)) :=
    (Int.cast_injective (α := ℚ)).comp hz
  have hb' : AffineBudget m (finrank ℚ (PairSpace I d) * (a*b)) L
      (Fintype.card β) (2 * (k*h)) ε := by
    simpa [I, finrank_pairSpace, pairDimension] using hb
  have hm := projection_average T (ht.le.trans hs) hc le_rfl g hi U
    (fun i => Classical.choice ((P i).data z hu (hp i))) hb' hd
    (PairSpace.coord (I := I) (d := d)) (fun i => (P i).coordinate_witness)
  have he (x : α × β) : loss T (g x.1 x.2) =
      loss S (specialize ((poleSample P z).a x) ((poleSample P z).b x)) :=
    (P x.1).loss_eq hu (z x.2)
  simp_rw [he, ht] at hm
  simpa [I] using hm

end ConnectedDS
