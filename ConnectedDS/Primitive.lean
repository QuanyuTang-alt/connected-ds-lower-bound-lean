module

public import ConnectedDS.ReductionMod
import Mathlib.Tactic.FieldSimp

public section
open Polynomial Module IsLocalization
open scoped Classical
noncomputable section
namespace ConnectedDS

theorem ratPoly_C (a : ℤ) : ratPoly (C a) = C (a : ℚ) := by simp [ratPoly]

theorem ratPoly_degree (q : ℤ[X]) : (ratPoly q).natDegree = q.natDegree :=
  natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ)) q

namespace Affine
variable {p : ℕ} [Fact p.Prime]

theorem primitive_ne_zero {q : ℤ[X]} (hq : q.IsPrimitive) : red p q ≠ 0 := by
  intro he
  have hd : C (p : ℤ) ∣ q := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have h := congrArg (fun r : (ZMod p)[X] => r.coeff i) he
    simpa [red] using h
  have hu := (isPrimitive_iff_isUnit_of_C_dvd.mp hq (p : ℤ) hd).map
    (Int.castRingHom (ZMod p))
  simp at hu

/-- Take a scalar multiple over the rationals whose coefficients are
integral and whose reduction remains nonzero. -/
theorem primitive_multiple (p : ℕ) [Fact p.Prime] {f : ℚ[X]} (hf : f ≠ 0) :
    ∃ q : ℤ[X], red p q ≠ 0 ∧ ∃ c : ℚ, ratPoly q = c • f := by
  let q := integerNormalization (nonZeroDivisors ℤ) f
  have hn : q ≠ 0 := fun h => hf ((IsFractionRing.integerNormalization_eq_zero_iff).mp h)
  obtain ⟨a,_,ha⟩ := integerNormalization_spec (nonZeroDivisors ℤ) f
  have he : ratPoly q = (a : ℚ) • f := by
    change ratPoly q = a • f at ha
    rw [ha, zsmul_eq_mul, Polynomial.smul_eq_C_mul, map_intCast]
  have hc : (q.content : ℚ) ≠ 0 := by
    exact Int.cast_ne_zero.mpr (fun h => hn (content_eq_zero_iff.mp h))
  have he' : (q.content : ℚ) • ratPoly q.primPart = (a : ℚ) • f := by
    rw [Polynomial.smul_eq_C_mul, ← ratPoly_C, ← map_mul, ← q.eq_C_content_mul_primPart, he]
  refine ⟨q.primPart, primitive_ne_zero q.isPrimitive_primPart, (q.content : ℚ)⁻¹ * a, ?_⟩
  rw [← smul_smul, ← he', inv_smul_smul₀ hc]

/-- Clear the quotient by D first. This keeps an actual nonzero
multiple of the reduced divisor even if the initial rational vector
had denominators divisible by p. -/
theorem divisible_residue {T : Submodule ℚ ℚ[X]} {f : ℚ[X]} {D : ℤ[X]} {d : ℕ}
    (hd : red p D ≠ 0) (hf : f ∈ T) (hn : f ≠ 0) (hb : f.natDegree ≤ d)
    (he : ratPoly D ∣ f) :
    ∃ q : ℤ[X], ratPoly q ∈ T ∧ q.natDegree ≤ d ∧ red p q ≠ 0 ∧ red p D ∣ red p q := by
  obtain ⟨g,rfl⟩ := he
  obtain ⟨q,hq,c,hc⟩ := primitive_multiple p (right_ne_zero_of_mul hn)
  have hx : ratPoly (D * q) = c • (ratPoly D * g) := by
    rw [map_mul, hc, mul_smul_comm]
  refine ⟨D*q, hx.symm ▸ T.smul_mem c hf, ?_, ?_, ?_⟩
  · rw [← ratPoly_degree, hx]
    exact (natDegree_smul_le _ _).trans hb
  · rw [map_mul]
    exact mul_ne_zero hd hq
  · rw [map_mul]
    exact dvd_mul_right _ _

end Affine
end ConnectedDS
