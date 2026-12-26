module

public import ConnectedDS.Primitive
public import Mathlib.RingTheory.Coprime.Lemmas

public section
open Polynomial
namespace ConnectedDS

/-- A monic left argument prevents a common rational factor from
disappearing upon reduction. -/
theorem coprime_of_reduction {p : ℕ} [Fact p.Prime] {f g : ℤ[X]} (hf : f.Monic)
    (h : IsCoprime (Affine.red p f) (Affine.red p g)) :
    IsCoprime (ratPoly f) (ratPoly g) := by
  refine isCoprime_of_dvd _ _ (fun he => (hf.map (Int.castRingHom ℚ)).ne_zero he.1) ?_
  intro z hz _ hzf hzg
  obtain ⟨a,_,hi,haz⟩ := exists_monic_irreducible_factor z hz
  obtain ⟨q,hq,c,hc⟩ := Affine.primitive_multiple p hi.ne_zero
  have hn : ratPoly q ≠ 0 :=
    fun he => hq (by rw [ratPoly_injective (he.trans (map_zero ratPoly).symm), map_zero])
  have hc0 : C c ≠ 0 := by
    rw [hc,Polynomial.smul_eq_C_mul] at hn
    exact left_ne_zero_of_mul hn
  have hd (r : ℤ[X]) (hr : z ∣ ratPoly r) : q.primPart ∣ r := by
    rw [Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ r q.isPrimitive_primPart]
    refine (map_dvd ratPoly q.primPart_dvd).trans ?_
    rw [hc,Polynomial.smul_eq_C_mul]
    have hu : IsUnit (C c) := (isUnit_iff_ne_zero.mpr (fun he => hc0 (by rw [he,map_zero]))).map C
    exact (hu.mul_left_dvd).mpr (haz.trans hr)
  have hu := h.isUnit_of_dvd' (map_dvd (Affine.red p) (hd f hzf))
    (map_dvd (Affine.red p) (hd g hzg))
  have hl := hf.isUnit_leadingCoeff_of_dvd (hd f hzf)
  have he := Polynomial.natDegree_eq_zero_of_isUnit hu
  change (q.primPart.map (Int.castRingHom (ZMod p))).natDegree = 0 at he
  rw [natDegree_map_eq_of_isUnit_leadingCoeff _ hl, natDegree_primPart,
    ← ratPoly_degree, hc, Polynomial.smul_eq_C_mul, natDegree_mul hc0 hi.ne_zero,
    natDegree_C, zero_add] at he
  exact hi.natDegree_pos.ne' he

end ConnectedDS
