module

public import ConnectedDS.MinorSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
set_option linter.unusedSectionVars false
open Matrix Finset Polynomial
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Reader

variable {V J I : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  [Fintype I] [DecidableEq I]

variable {R : Type} [CommRing R]

@[expose] def amplitude (s : Finset V) (i : V) : R[X] :=
  if i ∈ s then X + C 1 else 1

theorem amplitude_product (s b : Finset V) :
    (∏ i ∈ b, amplitude (R := R) s i) = (X + C 1)^(s ∩ b).card := by
  simp only [amplitude,prod_ite_mem,prod_const,inter_comm b s]

theorem incidence (s b : Finset V) (z : R) :
    ((∏ i ∈ b, amplitude s i) * C z).coeff s.card = if s ⊆ b then z else 0 := by
  rw [amplitude_product,coeff_mul_C,coeff_X_add_C_pow]
  by_cases h : s ⊆ b
  · rw [inter_eq_left.mpr h]; simp [h]
  · have hs : (s ∩ b).card < s.card :=
      card_lt_card ⟨inter_subset_left, fun k => h (Subset.trans k inter_subset_right)⟩
    simp [h,Nat.choose_eq_zero_of_lt hs]

theorem auxiliary (F : Matrix V J R) (h : Fᵀ * F = 1) (s : Finset V) :
    let G := F.map (C : R →+* R[X])
    let H := G.submatrix (Subtype.val : s → V) id
    Gᵀ * (diagonal (amplitude (R := R) s) * G) = (1 : Matrix J J R[X]) + (X : R[X]) • (Hᵀ * H) := by
  intro G H
  have hh : Gᵀ * G = 1 := by
    change (Fᵀ.map C) * F.map C = _
    rw [← Matrix.map_mul,h,Matrix.map_one] <;> simp
  rw [← hh]
  apply Matrix.ext
  intro i j
  rw [Matrix.add_apply, Matrix.smul_apply,smul_eq_mul, Matrix.mul_apply ]
  simp only [diagonal_mul]
  simp only [Matrix.mul_apply,transpose_apply]
  rw [show ∑ k : s, H k i * H k j = ∑ k ∈ s, G k i * G k j from
    (sum_subtype s (p := fun i => i ∈ s) (fun _ => Iff.rfl) (fun k => G k i * G k j)).symm]
  rw [show (∑ k ∈ s, G k i * G k j) =
    ∑ k, if k ∈ s then G k i * G k j else 0 by rw [← sum_filter];simp,
    Finset.mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  by_cases hk : k ∈ s <;> simp [amplitude,hk]; ring

theorem inclusion (F : Matrix V J R) (h : Fᵀ * F = 1) (s : Finset V) :
    (∑ b ∈ powersetCard (Fintype.card J) (univ : Finset V),
      if s ⊆ b then minor (F*Fᵀ) b else 0) = minor (F*Fᵀ) s := by
  let G := F.map (C : R →+* R[X])
  let H := G.submatrix (Subtype.val : s → V) id
  have hm (b : Finset V) : minor (G * Gᵀ) b = C (minor (F*Fᵀ) b) := by
    change minor (F.map C * Fᵀ.map C) b = _
    rw [← Matrix.map_mul, minor,minor, RingHom.map_det];rfl
  have hh : H * Hᵀ = (part (F*Fᵀ) s).map C := by
    have hd : (part (F*Fᵀ) s).map C = part ((F * Fᵀ).map C) s := rfl
    rw [hd,Matrix.map_mul,part,submatrix_mul _ _ _ id _ Function.bijective_id]
    rfl
  have he := weighted G (amplitude (R := R) s)
  rw [show Gᵀ * (diagonal (amplitude (R := R) s) * G) = (1 : Matrix J J R[X]) + (X : R[X]) • (Hᵀ * H) from auxiliary F h s,
    ← Matrix.smul_mul,det_one_add_mul_comm,Matrix.mul_smul,hh] at he
  have hc := congrArg (fun p : R[X] => p.coeff s.card) he
  simp only [finsetSum_coeff,hm,incidence] at hc
  exact hc.trans (by simpa [minor] using top_coeff (part (F*Fᵀ) s))

end Reader
end ConnectedDS
