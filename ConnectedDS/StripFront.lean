module

public import ConnectedDS.StripSplit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Filter Polynomial
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Strip
open PathPoly
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} {t : ℝ}

/-- Determinant and the first diagonal block of the inverse. -/
structure Front (S : Strip I n) (t : ℝ) : Prop where
  nz : ev t S.polys.1 ≠ 0
  det : (S.mat t).det = (ev t S.polys.1) ^ Fintype.card I
  top : compression (S.mat t) (first I n) =
    (ev t S.polys.2 / ev t S.polys.1) • (1 : Matrix I I ℝ)

theorem Front.unit {S : Strip I n} (h : S.Front t) : IsUnit (S.mat t).det := by
  rw [h.det]
  exact (isUnit_iff_ne_zero.mpr h.nz).pow _

theorem schur (S : Strip I (n+1)) (h : S.suffix.Front t) :
    ev t (factor (S.data 0).1) • (1 : Matrix I I ℝ) -
      S.upper t * (S.suffix.mat t)⁻¹ * (S.upper t)ᵀ =
      (ev t S.polys.1 / ev t S.suffix.polys.1) • (1 : Matrix I I ℝ) := by
  rw [S.schur_product h.top,← sub_smul,S.polys_succ]
  congr 1
  simp only [map_sub,map_mul,map_pow,ev_C]
  have hn := h.nz
  field_simp

theorem inverse_row (S : Strip I (n+1)) (h : S.suffix.Front t)
    (hn : ev t S.polys.1 ≠ 0) :
    ((first I (n+1)).submatrix (splitHead I n) id)ᵀ *
        ((S.mat t).submatrix (splitHead I n) (splitHead I n))⁻¹ =
      fromCols ((ev t S.suffix.polys.1 / ev t S.polys.1) • (1 : Matrix I I ℝ))
        (-((ev t S.suffix.polys.1 / ev t S.polys.1) • (S.upper t * (S.suffix.mat t)⁻¹))) := by
  rw [split_first,split_mat,block_front h.unit (S.schur h) (div_ne_zero hn h.nz), inv_div]

theorem front_succ (S : Strip I (n+1)) (h : S.suffix.Front t)
    (hn : ev t S.polys.1 ≠ 0) : S.Front t := by
  refine ⟨hn,?_,?_⟩
  · rw [← det_submatrix_equiv_self (splitHead I n), split_mat,
      block_eliminate _ _ _ _ h.unit, S.schur h,det_smul,det_one,mul_one,h.det,
      ← mul_pow,div_mul_cancel₀ _ h.nz]
  · have he : S.polys.2 = S.suffix.polys.1 := by rw [S.polys_succ]
    rw [compression,← pair_reindex _ _ _ (splitHead I n), inverse_row S h hn,
      split_first,fromCols_mul_fromRows,Matrix.mul_zero,add_zero,Matrix.mul_one,he]

theorem front (S : Strip I n) : ∀ᶠ t : ℝ in atTop, S.Front t := by
  induction n with
  | zero =>
    apply Eventually.of_forall
    intro t
    have hf : first I 0 = 0 := Subsingleton.elim _ _
    have he : S.polys = (1,0) := by simp [polys]
    constructor <;> simp [he,compression,hf]
  | succ n ih =>
    have hn : S.polys.1 ≠ 0 := (cont_degree _).1.ne_zero
    filter_upwards [ih S.suffix,eventually_ev_ne hn] with t h ht
    exact S.front_succ h ht

end Strip
end ConnectedDS
