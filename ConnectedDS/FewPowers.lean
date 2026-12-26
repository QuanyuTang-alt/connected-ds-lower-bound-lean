module

public import ConnectedDS.Peaks
public import ConnectedDS.WalkTest
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Module.ZMod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Finset Module Polynomial
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Chance
variable {I F : Type} [Field F] [Fintype I] {q p : ℕ}

@[expose] def Spread (v : I → F) (b : ℕ) :=
  ∀ s : Finset I, s.card ≤ b → ∃ i ∉ s, v i ≠ 0

@[expose] def Few (v : I → F) (d : ℕ) :=
  ∃ T : Finset F, T.card ≤ d ∧ ∀ i, v i ∈ T

@[expose] def low (F : Type) [Field F] (q : ℕ) :=
  ((univ : Finset (Fin (q+1) × Fin (q+1))).biUnion (fun e =>
    ((X^(e.1.val) - X^(e.2.val) : F[X]).roots.toFinset)))

theorem low_count : (low F q).card ≤ (q+1)^3 := by
  apply (card_biUnion_le).trans
  apply le_trans (sum_le_sum (g := fun _ => q+1) ?_)
  · rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,smul_eq_mul]
    exact le_of_eq (by ring)
  rintro ⟨i,j⟩ _
  apply (Multiset.toFinset_card_le _).trans
  apply (Polynomial.card_roots' _).trans
  apply (natDegree_sub_le _ _).trans
  simp only [natDegree_X_pow]
  exact max_le i.isLt.le j.isLt.le

theorem large_powers {t : F} (h : t ∉ low F q) :
    Function.Injective (fun i : Fin (q+1) => t^i.val) := by
  intro i j he
  by_contra hn
  have hn' : (X^i.val-X^j.val : F[X]) ≠ 0 := by
    intro h'
    have hh := congrArg natDegree (sub_eq_zero.mp h')
    simp only [natDegree_X_pow] at hh
    exact hn (Fin.ext hh)
  apply h
  refine mem_biUnion.mpr ⟨(i,j),mem_univ _,?_⟩
  rw [Multiset.mem_toFinset,Polynomial.mem_roots hn',Polynomial.IsRoot]
  simpa using sub_eq_zero.mpr he

omit [Field F] in
theorem too_many {U : Finset F} {f : Fin (q+1) → F} (hi : Function.Injective f)
    (h : U.card ≤ q) (hf : ∀ i, f i ∈ U) : False := by
  have hh := (card_le_card (show univ.image f ⊆ U from image_subset_iff.mpr (fun i _ => hf i))).trans h
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin] at hh
  omega

theorem zero_atom [CharZero F] {v : I → F} (hq : 0 < q) (hv : Spread v (4*q^4))
    (a : F) : atom v univ a ≤ 2 / (q:ℝ) := by
  by_contra! h
  obtain ⟨s,H,U,hs,hu,hh,hv'⟩ := inverse_atom hq h
  obtain ⟨i,hi,hn⟩ := hv s hs
  apply too_many (f := fun j : Fin (q+1) => (j.val : F)*v i) _ hu
  · intro j
    exact hh _ (by rw [← nsmul_eq_mul];exact H.nsmul_mem (hv' i hi) j.val)
  · intro j k he
    exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ hn he))

theorem prime_small [Fact p.Prime] [Algebra (ZMod p) F]
    {H : AddSubgroup F} {U : Finset F} (hu : U.card ≤ q) (hh : ∀ x ∈ H, x ∈ U)
    {x : F} (hx : x ∈ H) (hn : x ≠ 0) : p ≤ q := by
  let f (a : ZMod p) := a • x
  have hi : Function.Injective f := fun a b he => (smul_left_injective _ hn) he
  have hs : univ.image f ⊆ U := by
    apply image_subset_iff.mpr
    intro i _
    exact hh _ ((H.toZModSubmodule p).smul_mem i hx)
  have hc := card_le_card hs
  rw [card_image_of_injective _ hi,card_univ,ZMod.card] at hc
  exact hc.trans hu

theorem separate_subgroup [Fact p.Prime] [Algebra (ZMod p) F]
    {H : AddSubgroup F} {U : Finset F} (hu : U.card ≤ q) (hh : ∀ x ∈ H, x ∈ U)
    {t z : F} (ht : t ∉ low F q) (hz : z ≠ 0) :
    ∃ (c : ℕ) (f : Dual (ZMod p) F), c ≤ q ∧ (∀ x ∈ H, f x = 0) ∧ f (t^c*z) ≠ 0 := by
  obtain ⟨j,hj⟩ : ∃ j : Fin (q+1), t^j.val*z ∉ H := by
    by_contra! h
    exact too_many (f := fun i : Fin (q+1) => t^i.val*z)
      (fun i k he => large_powers ht (mul_right_cancel₀ hz he)) hu (fun i => hh _ (h i))
  obtain ⟨f,hf,he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (p := H.toZModSubmodule p) hj inferInstance
  refine ⟨j.val,f,Nat.le_of_lt_succ j.isLt,fun x hx => ?_,hf⟩
  rw [← Submodule.mem_bot (ZMod p),← he]
  exact ⟨x,hx,rfl⟩

end Chance
end ConnectedDS
