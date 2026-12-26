module

public import ConnectedDS.Primitive
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

public section
open Module Polynomial Finset
open scoped Classical
noncomputable section
namespace ConnectedDS
variable {α J V : Type} [Fintype α] [Fintype J]
  [AddCommGroup V] [Module ℚ V]

omit [Fintype α] [Fintype J] in
theorem cover_bound {s : Finset α} {I : Finset J} (A : J → Finset α) {b : ℝ}
    (h : ∀ x ∈ s, ∃ i ∈ I, x ∈ A i) (ha : ∀ i ∈ I, ((A i).card : ℝ) ≤ b) :
    (s.card : ℝ) ≤ I.card * b := by
  have hc : s ⊆ I.biUnion A := fun x hx => mem_biUnion.mpr (h x hx)
  have he : s.card ≤ ∑ i ∈ I, (A i).card := (card_le_card hc).trans card_biUnion_le
  refine (Nat.cast_le.mpr he).trans ?_
  rw [Nat.cast_sum]
  exact (sum_le_sum ha).trans_eq (by rw [sum_const,nsmul_eq_mul])

/-- The incidence bound for one polynomial after reduction. -/
structure RareDivisors (D : α → ℤ[X]) (p d : ℕ) (ρ : ℝ) : Prop where
  nonneg : 0 ≤ ρ
  nz : ∀ i, Affine.red p (D i) ≠ 0
  rare : ∀ t : (ZMod p)[X], t ≠ 0 → t.natDegree ≤ d →
    ((univ.filter (fun i => Affine.red p (D i) ∣ t)).card : ℝ) ≤ Fintype.card α * ρ

@[expose] def HasMultiple (D : ℤ[X]) (T : Submodule ℚ ℚ[X]) (d : ℕ) : Prop :=
  ∃ f ∈ T, f ≠ 0 ∧ f.natDegree ≤ d ∧ ratPoly D ∣ f

namespace RareDivisors
variable {D : α → ℤ[X]} {p d a : ℕ} [Fact p.Prime] {ρ : ℝ}

/-- Projecting an a-dimensional space onto one polynomial coordinate
incurs at most p^a possible residues, independently of its height. -/
theorem space (h : RareDivisors D p d ρ) (T : Submodule ℚ ℚ[X])
    [Module.Finite ℚ T] (ht : finrank ℚ T ≤ a) :
    ((univ.filter (fun i => HasMultiple (D i) T d)).card : ℝ) ≤
      (p : ℝ) ^ a * (Fintype.card α * ρ) := by
  let S := univ.filter (fun i => HasMultiple (D i) T d)
  have he : ∀ i ∈ S, ∃ q : ℤ[X], ratPoly q ∈ T ∧ q.natDegree ≤ d ∧
      Affine.red p q ≠ 0 ∧ Affine.red p (D i) ∣ Affine.red p q := by
    intro i hi
    obtain ⟨f,hf,hn,hb,hu⟩ := (mem_filter.mp hi).2
    exact Affine.divisible_residue (h.nz i) hf hn hb hu
  choose! q hq hdeg hn hd using he
  let I := S.image (fun i => Affine.red p (q i))
  have hc : I.card ≤ p ^ a := by
    refine (Affine.reduction_card T I ?_).trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos ht)
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact ⟨q i, hq i hi, rfl⟩
  let A := fun t => univ.filter (fun i => Affine.red p (D i) ∣ t)
  have hu : ∀ t ∈ I, ((A t).card : ℝ) ≤ Fintype.card α * ρ := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact h.rare _ (hn i hi) (natDegree_map_le.trans (hdeg i hi))
  refine (cover_bound (s := S) A ?_ hu).trans ?_
  · intro i hi
    exact ⟨_,mem_image_of_mem _ hi, mem_filter.mpr ⟨mem_univ _,hd i hi⟩⟩
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
      (mul_nonneg (Nat.cast_nonneg _) h.nonneg)

/-- The common kernel container is allowed to depend on i, but the
tangent space must be selected first. -/
theorem transverse (h : RareDivisors D p d ρ) (T : Submodule ℚ V) [Module.Finite ℚ T]
    (ht : finrank ℚ T ≤ a) (U : α → Submodule ℚ V) (f : J → V →ₗ[ℚ] ℚ[X])
    (witness : ∀ i, ∀ v ∈ U i, v ≠ 0 →
      ∃ j, f j v ≠ 0 ∧ (f j v).natDegree ≤ d ∧ ratPoly (D i) ∣ f j v) :
    ((univ.filter (fun i => T ⊓ U i ≠ ⊥)).card : ℝ) ≤
      Fintype.card J * ((p : ℝ) ^ a * (Fintype.card α * ρ)) := by
  let A := fun j => univ.filter (fun i => HasMultiple (D i) (T.map (f j)) d)
  rw [← card_univ]
  apply cover_bound A
  · intro i hi
    obtain ⟨v,hv,hn⟩ := (Submodule.ne_bot_iff _).mp (mem_filter.mp hi).2
    obtain ⟨j,hj,hb,hd⟩ := witness i v hv.2 hn
    exact ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,
      f j v, ⟨v,hv.1,rfl⟩,hj,hb,hd⟩⟩
  · intro j _
    exact h.space _ ((Submodule.finrank_map_le _ _).trans ht)

end RareDivisors
end ConnectedDS
