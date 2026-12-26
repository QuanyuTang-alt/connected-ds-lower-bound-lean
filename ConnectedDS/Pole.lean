module

public import ConnectedDS.Outputs
public import Mathlib.RingTheory.Coprime.Basic

public section
open Polynomial
open scoped Classical
noncomputable section
namespace ConnectedDS

/-- One affine substitution (R + z D J)/(D B). The variable part J/B
is regular along D and the fixed numerator is coprime to D. -/
structure Pole where
  D : ℤ[X]
  B : ℤ[X]
  R : ℤ[X]
  J : ℤ[X]
  den_ne : D * B ≠ 0
  slope_ne : D * J ≠ 0
  den_coprime : IsCoprime (ratPoly D) (ratPoly B)
  num_coprime : IsCoprime (ratPoly D) (ratPoly R)

namespace Pole
variable (P : Pole)

@[expose] def den := P.D * P.B
@[expose] def slope := P.D * P.J
@[expose] def num (z : ℤ) := P.R + C z * P.slope

theorem den_rat_ne : ratPoly P.den ≠ 0 :=
  fun h => P.den_ne (ratPoly_injective (h.trans (map_zero ratPoly).symm))

theorem slope_rat_ne : ratPoly P.slope ≠ 0 :=
  fun h => P.slope_ne (ratPoly_injective (h.trans (map_zero ratPoly).symm))

theorem divisor_ne : ratPoly P.D ≠ 0 := by
  intro he
  exact P.den_rat_ne (by rw [den, map_mul, he, zero_mul])

theorem divides_right {f g : ℚ[X]}
    (h : ratPoly P.D ∣ ratPoly P.den * f - ratPoly P.R * g) :
    ratPoly P.D ∣ g := by
  apply P.num_coprime.dvd_of_dvd_mul_left
  have hd : ratPoly P.D ∣ ratPoly P.den * f := by
    rw [den, map_mul, mul_assoc]
    exact dvd_mul_right _ _
  simpa only [sub_sub_cancel] using dvd_sub hd h

theorem divides_left {f : ℚ[X]}
    (h : ratPoly P.D ^ 2 ∣ ratPoly P.den * f) : ratPoly P.D ∣ f := by
  rw [pow_two, den, map_mul, mul_assoc] at h
  exact P.den_coprime.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left P.divisor_ne).mp h)

/-- A division-free formulation of the two pole conditions. It avoids
selecting inverses in a quotient ring or choosing an ordering of roots. -/
theorem divides_square {f g : ℚ[X]} {z : ℚ}
    (h : ratPoly P.den * f - ratPoly P.R * g + z • (-(ratPoly P.slope * g)) = 0) :
    ratPoly P.D ^ 2 ∣ ratPoly P.den * f - ratPoly P.R * g := by
  rw [smul_neg, ← sub_eq_add_neg, sub_eq_zero] at h
  have hg : ratPoly P.D ∣ g := by
    apply P.divides_right (f := f)
    rw [h, slope, map_mul, smul_eq_C_mul, mul_assoc (ratPoly P.D)]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  rw [h, slope, map_mul, smul_eq_C_mul, pow_two]
  exact dvd_mul_of_dvd_right (mul_dvd_mul ((dvd_mul_right _ _)) hg) _

variable {I : Type} {d : ℕ}

/-- The two linear maps, with integral coefficient representations on
the actual inputs. -/
@[expose] def outputs : PairSpace I d →ₗ[ℚ] (I ⊕ I → ℚ[X]) where
  toFun x := Sum.elim
    (fun i => ratPoly P.den * PairSpace.polys d x (.inl i) -
      ratPoly P.R * PairSpace.polys d x (.inr i))
    (fun i => -(ratPoly P.slope * PairSpace.polys d x (.inr i)))
  map_add' := by
    intro x y
    funext i
    cases i <;> simp [mul_add] <;> ring
  map_smul' := by
    intro r x
    funext i
    cases i <;> simp [smul_sub, smul_neg]

theorem outputs_injective : Function.Injective (P.outputs (I := I) (d := d)) := by
  intro x y he
  have hr (i : I) : PairSpace.polys d x (.inr i) = PairSpace.polys d y (.inr i) :=
    mul_left_cancel₀ P.slope_rat_ne (neg_injective (congrFun he (.inr i)))
  apply PairSpace.polys_injective
  funext j
  cases j with
  | inr i => exact hr i
  | inl i =>
    have h := congrFun he (.inl i)
    simp only [outputs, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, hr i] at h
    exact mul_left_cancel₀ P.den_rat_ne (sub_left_injective h)

@[expose] def read (z : ℚ) (x : PairSpace I d) (i : I) :=
  P.outputs x (.inl i) + z • P.outputs x (.inr i)

/-- All specialization kernels lie in this same linear subspace. -/
@[expose] def container (I : Type) (d : ℕ) : Submodule ℚ (PairSpace I d) where
  carrier := {x | ∀ i, ratPoly P.D ^ 2 ∣ P.outputs x (.inl i)}
  zero_mem' := by intro i; simp
  add_mem' := by
    intro x y hx hy i
    rw [map_add, Pi.add_apply]
    exact dvd_add (hx i) (hy i)
  smul_mem' := by
    intro z x hx i
    rw [map_smul, Pi.smul_apply, smul_eq_C_mul]
    exact dvd_mul_of_dvd_right (hx i) _

theorem sub_mem_container (z : ℚ) {x y : PairSpace I d} (he : P.read z x = P.read z y) :
    x - y ∈ P.container I d := by
  intro i
  have hs : P.read z (x-y) i = 0 := by
    have h := congrFun he i
    unfold read at h ⊢
    rw [map_sub, Pi.sub_apply, Pi.sub_apply, smul_sub, sub_add_sub_comm, h, sub_self]
  exact P.divides_square (f := PairSpace.polys d (x-y) (.inl i))
    (g := PairSpace.polys d (x-y) (.inr i)) (z := z) hs

theorem coordinate_witness (x : PairSpace I d) (hx : x ∈ P.container I d) (hn : x ≠ 0) :
    ∃ j : I ⊕ I, PairSpace.coord j x ≠ 0 ∧ (PairSpace.coord j x).natDegree ≤ d ∧
      ratPoly P.D ∣ PairSpace.coord j x := by
  obtain ⟨j,hj⟩ : ∃ j : I ⊕ I, PairSpace.polys d x j ≠ 0 := by
    by_contra! he
    exact hn (PairSpace.polys_injective ((funext he).trans (map_zero _).symm))
  have hr (i : I) (hi : PairSpace.polys d x (.inr i) ≠ 0) :
      ∃ j : I ⊕ I, PairSpace.coord j x ≠ 0 ∧ (PairSpace.coord j x).natDegree ≤ d ∧
        ratPoly P.D ∣ PairSpace.coord j x :=
    ⟨.inr i,hi,assemble_degree _,P.divides_right (f := PairSpace.polys d x (.inl i))
      ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans (hx i))⟩
  cases j with
  | inr i => exact hr i hj
  | inl i =>
    by_cases hi : PairSpace.polys d x (.inr i) = 0
    · refine ⟨.inl i,hj,assemble_degree _,P.divides_left ?_⟩
      have h : ratPoly P.D ^ 2 ∣ ratPoly P.den * PairSpace.polys d x (.inl i) -
          ratPoly P.R * PairSpace.polys d x (.inr i) := hx i
      rw [hi, mul_zero, sub_zero] at h
      exact h
    · exact hr i hi

end Pole
end ConnectedDS
