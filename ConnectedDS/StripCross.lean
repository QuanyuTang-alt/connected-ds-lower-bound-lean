module

public import ConnectedDS.StripFront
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

@[expose] def cross (S : Strip I n) (t : ℝ) :=
  (first I n)ᵀ * (S.mat t)⁻¹ * S.last

theorem cross_single (S : Strip I 1) (h : S.suffix.Front t) (hn : ev t S.polys.1 ≠ 0) :
    S.cross t = ((ev t T)^0 / ev t S.polys.1) • S.links := by
  rw [cross,← pair_reindex _ _ _ (splitHead I 0),inverse_row S h hn,split_last_single,
    fromCols_mul_fromRows,Matrix.mul_zero,add_zero,Matrix.smul_mul,Matrix.one_mul]
  have he : S.suffix.polys = (1,0) := by simp [polys]
  have hl : S.suffix.links = 1 := by simp [links]
  rw [he,links_succ,hl,Matrix.mul_one,pow_zero]
  simp

theorem cross_step (S : Strip I (n+2)) (h : S.suffix.Front t) (hn : ev t S.polys.1 ≠ 0) :
    S.cross t = ((ev t S.suffix.polys.1 / ev t S.polys.1) * ev t T) •
      (S.link 0 * S.suffix.cross t) := by
  rw [cross,← pair_reindex _ _ _ (splitHead I (n+1)),inverse_row S h hn,split_last,
    fromCols_mul_fromRows,Matrix.mul_zero,zero_add]
  simp only [upper,cross,Matrix.neg_mul,Matrix.smul_mul,smul_smul,
    smul_neg,neg_smul,neg_neg,Matrix.mul_assoc]

theorem cross_value (S : Strip I (n+1)) :
    ∀ᶠ t : ℝ in atTop, S.cross t = ((ev t T)^n / ev t S.polys.1) • S.links := by
  induction n with
  | zero =>
    filter_upwards [S.front,S.suffix.front] with t h hs
    exact S.cross_single hs h.nz
  | succ n ih =>
    filter_upwards [S.front,S.suffix.front,ih S.suffix] with t h hs he
    rw [S.cross_step hs h.nz,he,Matrix.mul_smul,smul_smul,S.links_succ]
    congr 1
    have h0 := hs.nz
    have h1 := h.nz
    field_simp
    ring

end Strip
end ConnectedDS
