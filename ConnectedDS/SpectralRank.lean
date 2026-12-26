module

public import ConnectedDS.ProfileRank
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Filter Polynomial Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] {A : Matrix I I ℝ}

omit [Fintype I] [DecidableEq I] in
theorem rank_sum (M N : Matrix I J ℝ) : (M+N).rank ≤ M.rank + N.rank := by
  rw [← finrank_range_mulVecLin,← finrank_range_mulVecLin M,← finrank_range_mulVecLin N,
    Matrix.mulVecLin_add]
  apply le_trans _ (Submodule.finrank_add_le_finrank_add_finrank _ _)
  apply Submodule.finrank_mono
  rintro _ ⟨x,rfl⟩
  exact Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨x,rfl⟩,rfl⟩

theorem rank_shift (h : A.IsHermitian) (t : ℝ) :
    (shift A t).rank = Fintype.card {i // t ≠ h.eigenvalues i} := by
  let e := Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary
  have he : shift A t = e (diagonal (fun i => t - h.eigenvalues i)) := by
    have hg : diagonal (fun i => t - h.eigenvalues i) =
        t • (1 : Matrix I I ℝ) - diagonal (RCLike.ofReal ∘ h.eigenvalues) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hg,map_sub,map_smul,map_one,shift]
    exact congrArg (fun M => t • (1 : Matrix I I ℝ) - M) h.spectral_theorem
  rw [he]
  unfold e
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star]
  simp [-isUnit_iff_ne_zero, -Unitary.coe_star, rank_diagonal,sub_ne_zero]

theorem mult_eq (h : A.IsHermitian) (t : ℝ) :
    A.charpoly.rootMultiplicity t = Fintype.card {i // t = h.eigenvalues i} := by
  rw [← count_roots,h.roots_charpoly_eq_eigenvalues,Multiset.count_map]
  simp [Fintype.card_subtype,← Finset.filter_val]

theorem rank_plus_mult (h : A.IsHermitian) (t : ℝ) :
    (shift A t).rank + A.charpoly.rootMultiplicity t = Fintype.card I := by
  rw [rank_shift h,mult_eq h,add_comm]
  simp only [ne_eq,Fintype.card_subtype_compl]
  exact Nat.add_sub_of_le (Fintype.card_subtype_le _)

theorem mult_one (h : A.IsHermitian) (t : ℝ) (v : I → ℝ)
    (hu : (A - outer v).charpoly.eval t ≠ 0) : A.charpoly.rootMultiplicity t ≤ 1 := by
  rw [char_eval,show shift (A - outer v) t = shift A t + outer v by unfold shift; abel] at hu
  have hh := rank_sum (shift A t) (outer v)
  rw [Matrix.rank_of_det_ne_zero hu] at hh
  have hb : (outer v).rank ≤ 1 :=
    (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans (by simp))
  have := rank_plus_mult h t
  omega

end ConnectedDS
