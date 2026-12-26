module

public import ConnectedDS.OrthogonalBasis
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Real
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Reader

set_option linter.unusedSectionVars false

variable {V J I : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  [Fintype I] [DecidableEq I]

variable {M : Matrix V V ℝ}

theorem sq_total (x : V → ℝ) : ∑ i, x i ^ 2 = x ⬝ᵥ x := by simp [dotProduct,sq]

theorem self_ge (x : V → ℝ) : 0 ≤ x ⬝ᵥ x := by
  rw [← sq_total]; exact sum_nonneg (fun i _ => sq_nonneg _)

theorem self_pos {x : V → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  rw [← sq_total]
  exact sum_pos' (fun i _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩

theorem schwarz (x y : V → ℝ) : (x ⬝ᵥ y)^2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  rw [← sq_total,← sq_total];exact sum_mul_sq_le_sq_mul_sq univ x y

theorem small_kernel (A : Matrix J V ℝ) (hc : Fintype.card J < Fintype.card V) :
    ∃ v : V → ℝ, v ≠ 0 ∧ A *ᵥ v = 0 := by
  by_contra! hn
  have hi : Function.Injective A.mulVecLin := by
    intro x y he
    by_contra h
    exact hn (x-y) (sub_ne_zero.mpr h) (by rw [mulVec_sub]; exact sub_eq_zero.mpr he)
  have ht := LinearMap.finrank_le_finrank_of_injective hi
  simp only [Module.finrank_pi] at ht
  exact hc.not_ge ht

namespace Frame
variable (D : Frame M I)

theorem restricted {J : Type} [Fintype J] [DecidableEq J] {f : J → I} (hf : Function.Injective f)
    (y : J → ℝ) :
    let x := D.U.submatrix id f *ᵥ y
    x ⬝ᵥ x = y ⬝ᵥ y ∧ x ⬝ᵥ (M *ᵥ x) = ∑ j, D.val (f j) * y j ^ 2 := by
  let A := D.U.submatrix id f
  have hh : Aᵀ * A = 1 := by
    have hl := submatrix_mul D.Uᵀ D.U f id f Function.bijective_id
    rw [D.orth,submatrix_one _ hf] at hl
    exact hl.symm
  have hs : Aᵀ * (M * A) = diagonal (D.val ∘ f) := by
    have he : D.Uᵀ * (M * D.U) = diagonal D.val := by
      rw [D.act,← Matrix.mul_assoc,D.orth,Matrix.one_mul]
    rw [← submatrix_diagonal _ _ hf, ← he,submatrix_mul _ _ _ id _ Function.bijective_id,
        submatrix_mul M D.U _ id _ Function.bijective_id]
    rfl
  change (A *ᵥ y) ⬝ᵥ _ = _ ∧ (A *ᵥ y) ⬝ᵥ (M *ᵥ (A *ᵥ y)) = _
  constructor
  · rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,mulVec_mulVec, hh,one_mulVec]
  · rw [dotProduct_comm, dotProduct_mulVec _ A, ← mulVec_transpose,mulVec_mulVec y,
      mulVec_mulVec, hs,dotProduct]
    apply sum_congr rfl
    intro j _
    rw [mulVec_diagonal]; simp [sq,mul_assoc]

theorem count_above (A : Matrix J V ℝ) (T : ℝ)
    (hA : ∀ x : V → ℝ, A *ᵥ x = 0 → x ⬝ᵥ (M *ᵥ x) ≤ T * (x ⬝ᵥ x)) :
    (univ.filter (fun i => T < D.val i)).card ≤ Fintype.card J := by
  let s := univ.filter (fun i => T < D.val i)
  by_contra! he
  obtain ⟨y,hy,ha⟩ := small_kernel (A * D.U.submatrix id (Subtype.val : s → I)) (by
    rwa [Fintype.card_coe])
  rw [← mulVec_mulVec] at ha
  have hx := hA _ ha
  obtain ⟨h1,h2⟩ := D.restricted (Subtype.val_injective (p := fun i => i ∈ s)) y
  rw [h2,h1,← sq_total,Finset.mul_sum] at hx
  apply hx.not_gt
  refine sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right
    (mem_filter.mp i.property).2.le (sq_nonneg _)) ?_
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
  exact ⟨i,mem_univ _,mul_lt_mul_of_pos_right (mem_filter.mp i.property).2 (sq_pos_of_ne_zero hi)⟩

end Frame

end Reader
end ConnectedDS
