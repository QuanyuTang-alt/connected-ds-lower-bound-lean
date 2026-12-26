module

public import ConnectedDS.Continuant
public import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

public section
open Polynomial
namespace ConnectedDS

theorem coprime_change {A : Type} [CommRing A] {x y z : A} (h : IsCoprime x y)
    (hd : x ∣ z - y) : IsCoprime x z := by
  obtain ⟨a,ha⟩ := hd
  rw [show z = y + x * a by rw [← ha]; ring, IsCoprime.add_mul_left_right_iff]
  exact h

theorem coprime_unit {A : Type} [CommRing A] (x : A) {y : A} (hy : IsUnit y) :
    IsCoprime x y := isCoprime_one_right.of_isCoprime_of_dvd_right hy.dvd

namespace PathPoly
variable {A : Type} [CommRing A] (φ : ℤ[X] →+* A)

theorem Y_tau : IsCoprime Y tau := by
  refine ⟨1,-(tau^2 - tau - 1),?_⟩
  simp only [Y,U,tau,map_ofNat]
  ring

theorem YT (h : IsUnit (φ (C 16))) : IsCoprime (φ Y) (φ T) := by
  rw [T,map_mul,map_pow]
  exact (coprime_unit _ h).mul_right ((Y_tau.map φ).pow_right)

/-- No root of a cleared continuant is a root of the denominator T. -/
theorem cont_T (h : IsUnit (φ (C 16))) (s : List (ℤ × ℤ)) :
    IsCoprime (φ (cont s).1) (φ T) := by
  induction s with
  | nil => rw [cont_nil, map_one]; exact isCoprime_one_left
  | cons a s ih =>
    apply IsCoprime.symm
    apply coprime_change ((YT φ h).mul_left ih).symm
    rw [cont_cons]
    simp only [factor, map_sub, map_mul, map_pow]
    exact ⟨-(φ (C a.1) * φ (cont s).1) - φ (C a.2) * φ T * φ (cont s).2, by ring⟩

theorem consecutive (h : IsUnit (φ (C 16))) {s : List (ℤ × ℤ)}
    (hw : ∀ a ∈ s, IsUnit (φ (C a.2))) :
    IsCoprime (φ (cont s).1) (φ (cont s).2) := by
  induction s with
  | nil => simp only [cont_nil, map_one]; exact isCoprime_one_left
  | cons a s ih =>
    specialize ih (fun b hb => hw b (List.mem_cons_of_mem _ hb))
    rw [cont_cons]
    simp only [map_sub, map_mul, map_pow]
    rw [IsCoprime.mul_sub_right_left_iff]
    exact (((coprime_unit _ (hw a List.mem_cons_self)).mul_right
      ((cont_T φ h s).pow_right)).mul_right ih).symm

end PathPoly
end ConnectedDS
