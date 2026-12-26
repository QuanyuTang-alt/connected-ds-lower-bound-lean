module

public import ConnectedDS.AffineMinor
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.FieldTheory.Finiteness

public section
open Polynomial Module Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

/-- Extend integral coefficients to the rationals. -/
@[expose] def ratPoly := mapRingHom (Int.castRingHom ℚ)

theorem ratPoly_injective : Function.Injective ratPoly :=
  Polynomial.map_injective _ (Int.cast_injective (α := ℚ))

namespace Affine
variable {p : ℕ} [Fact p.Prime] {ι : Type}

theorem red_C (a : ℤ) : red p (C a) = C (a : ZMod p) := by simp [red]

/-- A relation in characteristic zero between integral polynomials
must divide through by p arbitrarily often if the reductions are
independent. Descend on one nonzero coefficient. -/
theorem integral_relation {q : ι → ℤ[X]}
    (h : LinearIndependent (ZMod p) (fun i => red p (q i)))
    (s : Finset ι) (r : ι → ℤ) (he : ∑ i ∈ s, C (r i) * q i = 0)
    (k : ι) (hk : k ∈ s) : r k = 0 := by
  have hp := (Fact.out : p.Prime)
  by_contra hne
  induction heq : (r k).natAbs using Nat.strong_induction_on generalizing r with
  | ind m ih =>
    have hr : ∑ i ∈ s, (r i : ZMod p) • red p (q i) = 0 := by
      have e := congrArg (red p) he
      simp only [map_sum, map_mul, red_C, map_zero] at e
      simpa only [C_mul'] using e
    have hd : ∀ i ∈ s, (p : ℤ) ∣ r i := fun i hi =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        (linearIndependent_iff'.mp h s _ hr i hi)
    choose! u hu using hd
    have hn : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hz : ∑ i ∈ s, C (u i) * q i = 0 := by
      apply (mul_eq_zero.mp (show C (p : ℤ) * ∑ i ∈ s, C (u i) * q i = 0 from ?_)).resolve_left
        (C_ne_zero.mpr hn)
      rw [Finset.mul_sum, ← he]
      exact sum_congr rfl fun i hi => by rw [hu i hi, map_mul, mul_assoc]
    have hku : u k ≠ 0 := fun h0 => hne (by rw [hu k hk, h0, mul_zero])
    have hlt : (u k).natAbs < m := by
      rw [← heq, hu k hk, Int.natAbs_mul, Int.natAbs_natCast]
      exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hku) hp.one_lt
    exact ih _ hlt u hz hku rfl

theorem independent_lift {q : ι → ℤ[X]}
    (h : LinearIndependent (ZMod p) (fun i => red p (q i))) :
    LinearIndependent ℚ (fun i => ratPoly (q i)) := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, linearIndependent_iff']
  intro s r he i hi
  apply integral_relation h s r _ i hi
  apply ratPoly_injective
  simp only [map_sum, map_mul, map_zero]
  simpa [ratPoly, zsmul_eq_mul] using he

/-- The integral points of a rational subspace of dimension a yield at
most p^a distinct residues, without requiring a bounded integral basis. -/
theorem reduction_card (T : Submodule ℚ ℚ[X]) [Module.Finite ℚ T]
    (s : Finset (ZMod p)[X])
    (h : ∀ u ∈ s, ∃ q : ℤ[X], ratPoly q ∈ T ∧ red p q = u) :
    s.card ≤ p ^ finrank ℚ T := by
  let M := Submodule.span (ZMod p) (↑s : Set (ZMod p)[X])
  have hdim : finrank (ZMod p) M ≤ finrank ℚ T := by
    obtain ⟨b,hb,he,hi⟩ := exists_linearIndependent (ZMod p) (↑s : Set (ZMod p)[X])
    let _ : Fintype b := ((Finset.finite_toSet s).subset hb).fintype
    choose q hq hr using fun u : ↥b => h u.val (hb u.property)
    have hli : LinearIndependent ℚ (fun i => ratPoly (q i)) := by
      apply independent_lift (p := p)
      simp_rw [hr]
      exact hi
    have hle : Submodule.span ℚ (Set.range (fun i => ratPoly (q i))) ≤ T :=
      Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hq i)
    have hcard := Submodule.finrank_mono hle
    rw [finrank_span_eq_card hli] at hcard
    change finrank (ZMod p) (Submodule.span (ZMod p) (↑s : Set (ZMod p)[X])) ≤ _
    have hh := finrank_span_eq_card hi
    rw [Subtype.range_coe] at hh
    rw [← he, hh]
    exact hcard
  have hin : s.card ≤ Nat.card M := by
    let _ : Finite M := Finite.of_injective (Module.finBasis (ZMod p) M).equivFun
      (Module.finBasis (ZMod p) M).equivFun.injective
    let f : ↥s → M := fun u => ⟨u.val, Submodule.subset_span u.property⟩
    have hf : Function.Injective f := fun x y e => Subtype.ext (congrArg (fun t : M => t.val) e)
    simpa using Nat.card_le_card_of_injective f hf
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_eq_fintype_card, ZMod.card] at hin
  exact hin.trans (Nat.pow_le_pow_right (Fact.out : Nat.Prime p).pos hdim)

end Affine
end ConnectedDS
