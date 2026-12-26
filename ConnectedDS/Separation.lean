module

public import ConnectedDS.Slices
import Mathlib.Tactic.Positivity

public section
open Real Finset Module
open scoped Classical
noncomputable section
namespace ConnectedDS
variable {V J β α : Type} [AddCommGroup V] [Module ℚ V] [Fintype J] [Fintype β]

/-- At every translate we need interpolation only on the transverse
points. This lets the prime and minor depend on the translate. -/
@[expose] def TransverseInterpolation (S : Finset V) (T : V → Submodule ℚ V) (d : ℕ) : Prop :=
  ∀ U : Submodule ℚ V, ∀ C ⊆ S, (∀ x ∈ C, ∀ y ∈ C, y - x ∈ U) →
    (∀ x ∈ C, T x ⊓ U = ⊥) → Interpolates C d

/-- The paired data admit a rational linear recovery of the original
point. Only equality on the finite input set matters. -/
structure AffineData (S : Finset V) (U : Submodule ℚ V) (z : β → ℚ)
    (g : β → V → α) (J : Type) (H : ℝ) where
  pair : V → J ⊕ J → ℤ
  decode : ((J ⊕ J) → ℚ) →ₗ[ℚ] V
  recovers : ∀ x ∈ S, decode (fun j => (pair x j : ℚ)) = x
  size : ∀ x ∈ S, ∀ j, |(pair x j : ℝ)| ≤ H
  line : ∀ b, ∀ x ∈ S, ∀ y ∈ S, g b x = g b y →
    Affine.readLine (z b) (pair x) = Affine.readLine (z b) (pair y)
  kernel : ∀ b, ∀ x ∈ S, ∀ y ∈ S, g b x = g b y → x - y ∈ U

variable {S : Finset V} {T : V → Submodule ℚ V} {U : Submodule ℚ V}
  {z : β → ℚ} {g : β → V → α} {m d P : ℕ} {H ε : ℝ}

theorem AffineData.interpolating_bound (D : AffineData S U z g J H)
    (hz : Function.Injective z) (hs : S.card ≤ m)
    (hb : AffineBudget m d P (Fintype.card β) H ε)
    (C : Finset V) (hc : C ⊆ S) (hi : Interpolates C d) :
    ∑ b, (loss C (g b) : ℝ) ≤ Fintype.card β * (2 * ε * C.card) := by
  have hfi (v : ↥C → ℚ) : ∃ p, Low d p ∧ ∀ i : ↥C,
      p (fun j => (D.pair i.val j : ℚ)) = v i := by
    let f : V → ℚ := fun x => if h : x ∈ C then v ⟨x,h⟩ else 0
    obtain ⟨q,hq,he⟩ := hi f
    refine ⟨_, hq.pull D.decode, ?_⟩
    intro i
    rw [D.recovers i.val (hc i.property), he i.val i.property]
    simp [f, i.property]
  have he := Affine.slice_bound (fun i : ↥C => D.pair i.val) hz
    (fun b (i : ↥C) => g b i.val)
    (fun b i j => D.line b _ (hc i.property) _ (hc j.property))
    (by simpa using (card_le_card hc).trans hs)
    (fun i => D.size _ (hc i.property)) hfi hb
  simpa only [loss_subtype, Fintype.card_coe] using he

theorem AffineData.transverse_bound (D : AffineData S U z g J H)
    (hz : Function.Injective z) (hs : S.card ≤ m)
    (hb : AffineBudget m d P (Fintype.card β) H ε)
    (hi : TransverseInterpolation S T d)
    (C : Finset V) (hc : C ⊆ S) (ht : ∀ x ∈ C, T x ⊓ U = ⊥) :
    ∑ b, (loss C (g b) : ℝ) ≤ Fintype.card β * (2 * ε * C.card) := by
  rw [← mul_assoc]
  apply sum_loss_slices C U.mkQ
  · intro b x hx y hy he
    exact (Submodule.Quotient.eq U).mpr (D.kernel b x (hc hx) y (hc hy) he)
  · intro A ha hf
    rw [mul_assoc]
    apply D.interpolating_bound hz hs hb A (ha.trans hc)
    apply hi U A (ha.trans hc) _ (fun x hx => ht x (ha hx))
    exact fun x hx y hy => (Submodule.Quotient.eq U).mp (hf y hy x hx)

/-- Sum of image deficits over a family of affine projections. -/
theorem AffineData.bound (D : AffineData S U z g J H)
    (hz : Function.Injective z) (hs : S.card ≤ m)
    (hb : AffineBudget m d P (Fintype.card β) H ε)
    (hi : TransverseInterpolation S T d) :
    ∑ b, (loss S (g b) : ℝ) ≤ Fintype.card β *
      ((S.filter (fun x => T x ⊓ U ≠ ⊥)).card + 2 * ε * S.card) := by
  let r := fun x => T x ⊓ U = ⊥
  let C := S.filter r
  have hc : C ⊆ S := filter_subset _ _
  have ht : ∀ x ∈ C, T x ⊓ U = ⊥ := fun x hx => (mem_filter.mp hx).2
  have hh := D.transverse_bound hz hs hb hi C hc ht
  have hl (b : β) : (loss S (g b) : ℝ) ≤ ((S.filter (fun x => ¬r x)).card : ℝ) +
      (loss C (g b) : ℝ) := by
    exact_mod_cast loss_remove S r (g b)
  refine (sum_le_sum (fun b _ => hl b)).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_add]
  refine add_le_add le_rfl (hh.trans ?_)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hc))
    (mul_nonneg (by norm_num) hb.nonneg)) (Nat.cast_nonneg _)

/-- The small spaces depend only on S and the dimension and degree
parameters. In particular they are chosen before the maps. -/
theorem separation [FiniteDimensional ℚ V] {a b D : ℕ}
    (S : Finset V) (hc : S.card < b ^ a) (hd : a * b ≤ D) :
    ∃ T : V → Submodule ℚ V, (∀ x ∈ S, finrank ℚ (T x) < a) ∧
      TransverseInterpolation S T (finrank ℚ V * D) :=
  deletion_interpolation S hc hd

end ConnectedDS
