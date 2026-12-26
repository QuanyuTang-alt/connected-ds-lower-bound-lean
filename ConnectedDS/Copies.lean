module

public import ConnectedDS.CrossMinor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Reader

set_option linter.unusedSectionVars false

variable {V J I : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  [Fintype I] [DecidableEq I]

variable {F : Matrix V J ℝ} {M : Matrix V V ℝ} {Z : ℝ}

variable {s b : Finset V}

structure Copies (M : Matrix V V ℝ) (s b : Finset V) where
  dst : V → ↥b
  fixes : ∀ j : b, dst j.val = j
  agrees : ∀ i, M i = M (dst i).val
  hits : ∀ i, i ∉ b → (dst i).val ∈ s

theorem Sole.copies (h : Support M F Z) (u : Sole F Z s b) (a : Binary M)
    (he : part M s = 1) : Nonempty (Copies M s b) := by
  choose f hf using fun i (hi : i ∉ b) => u.copy h a hi he
  refine ⟨⟨fun i => if hi : i ∈ b then ⟨i,hi⟩ else ⟨(f i hi).val,u.sub (f i hi).property⟩,
    fun i => ?_, fun i => ?_, fun i hi => ?_⟩⟩
  · simp [i.property]
  · split_ifs with hi
    · rfl
    exact hf i hi
  · simp [hi]

theorem Support.frame_of_rows (h : Support M F Z) {i j : V} (he : M i = M j) :
    F i = F j := by
  obtain ⟨D,hd,hZ⟩ := h.factor
  have hu : IsUnit D.det := isUnit_iff_ne_zero.mpr (abs_pos.mp (h.pos.trans_eq hZ.symm))
  have hF : M * (F * D⁻¹) = F := by
    rw [hd, ← Matrix.mul_assoc, Matrix.mul_assoc (F*D),h.orth,Matrix.mul_one,
      Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hu,Matrix.mul_one]
  rw [← hF]
  funext k
  simp only [Matrix.mul_apply,he]

namespace Copies
variable (C : Copies M s b)

@[expose] def mult (j : b) := (univ.filter (fun i => C.dst i = j)).card

@[expose] def membership : Matrix V b ℝ := of fun i j => if C.dst i = j then 1 else 0

theorem membership_gram :
    C.membershipᵀ * C.membership = diagonal (fun i => (C.mult i : ℝ)) := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases he : i = j
  · subst j
    simp [membership,mult,← sum_filter,filter_filter]
  · rw [diagonal_apply_ne _ he]
    apply sum_eq_zero
    intro k _
    simp only [membership,of_apply,transpose_apply]
    split_ifs <;> first | simp;done | grind

theorem copy_frame (h : Support M F Z) (e : b ≃ J) :
    F.submatrix id e = C.membership * F.submatrix (Subtype.val : b → V) e := by
  ext i j
  simp [Matrix.mul_apply,membership]
  exact congrFun (h.frame_of_rows (C.agrees i)) _

theorem normalized (h : Support M F Z) (u : Sole F Z s b) :
    diagonal (fun i => (C.mult i : ℝ)) * part (gram F) b = 1 := by
  let e : b ≃ J := Fintype.equivOfCardEq (by simpa using u.size)
  let L := F.submatrix (Subtype.val : b → V) e
  have hh : (F.submatrix id e)ᵀ * F.submatrix id e = 1 := by
    have hh := submatrix_mul Fᵀ F e id e Function.bijective_id
    rw [h.orth,submatrix_one_equiv] at hh
    exact hh.symm
  rw [C.copy_frame h e,transpose_mul, ← Matrix.mul_assoc,Matrix.mul_assoc _ C.membershipᵀ C.membership,
    C.membership_gram] at hh
  have he : part (gram F) b = L * Lᵀ := by
    rw [part,gram,submatrix_mul _ _ _ e _ e.bijective];rfl
  rw [he,← Matrix.mul_assoc,mul_eq_one_comm,← Matrix.mul_assoc]
  exact hh

theorem diagonal_size (h : Support M F Z) (u : Sole F Z s b) (j : b) :
    (C.mult j : ℝ) * gram F j.val j.val = 1 := by
  have he := congrArg (fun A : Matrix b b ℝ => A j j) (C.normalized h u)
  simpa [diagonal_mul,part] using he

theorem product (h : Support M F Z) (u : Sole F Z s b) :
    ∏ j : b, (C.mult j : ℝ) = Z := by
  have he := congrArg det (C.normalized h u)
  rw [det_mul,det_one,det_diagonal] at he
  have hp := u.unit
  exact mul_right_cancel₀ (show minor (gram F) b ≠ 0 by
    intro hz;rw [hz,mul_zero] at hp;exact zero_ne_one hp) (he.trans hp.symm)

end Copies

end Reader
end ConnectedDS
