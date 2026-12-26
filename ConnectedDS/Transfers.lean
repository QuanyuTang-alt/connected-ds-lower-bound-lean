module

public import ConnectedDS.OrthogonalBasis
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

variable {W : Type} [Fintype W] [DecidableEq W] {N : Matrix W W ℝ}

theorem Binary.integer (a : Binary M) : ∃ A : Matrix V V ℤ, M = A.map (Int.castRingHom ℝ) := by
  refine ⟨of fun i j => if M i j = 0 then 0 else 1,?_⟩
  ext i j
  rcases a.bit i j with h|h <;> simp [h]

/-- Isometric change of basis, also used for a change of vertex type. -/
structure Switch (M : Matrix V V ℝ) (N : Matrix W W ℝ) where
  O : Matrix W V ℝ
  orth : Oᵀ * O = 1
  full : O * Oᵀ = 1
  act : N * O = O * M

namespace Switch
variable (C : Switch M N)

@[expose] def move (D : Frame M I) : Frame N I where
  U := C.O * D.U
  val := D.val
  orth := by
    rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc D.Uᵀ,C.orth,Matrix.mul_one,D.orth]
  full := by
    rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ D.U,D.full,Matrix.mul_one,C.full]
  act := by
    rw [← Matrix.mul_assoc,C.act,Matrix.mul_assoc,D.act,Matrix.mul_assoc]

theorem support (a : Binary N) {F : Matrix V J ℝ} {Z : ℝ} (h : Support M F Z) :
    Support N (C.O * F) Z := by
  refine ⟨?_,?_,h.pos,a.integer⟩
  · rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Fᵀ,C.orth,Matrix.mul_one,h.orth]
  obtain ⟨D,hd,hz⟩ := h.factor
  refine ⟨D,?_,hz⟩
  have he := congrArg (· * C.Oᵀ) C.act
  rw [Matrix.mul_assoc,C.full,Matrix.mul_one] at he
  refine he.trans ?_
  refine (congrArg (fun A => C.O * A * C.Oᵀ) hd).trans ?_
  rw [transpose_mul]
  simp only [Matrix.mul_assoc]

@[expose] def byEquiv (M : Matrix V V ℝ) (e : W ≃ V) :
    Switch M (M.submatrix e e) where
  O := (1 : Matrix V V ℝ).submatrix e id
  orth := by
    have h := submatrix_mul (1 : Matrix V V ℝ) (1 : Matrix V V ℝ) id e id e.bijective
    rw [Matrix.one_mul,submatrix_id_id] at h
    rw [transpose_submatrix,transpose_one]
    exact h.symm
  full := by
    rw [transpose_submatrix,transpose_one]
    rw [← submatrix_mul _ _ _ id _ Function.bijective_id,Matrix.one_mul,submatrix_one_equiv]
  act := by
    rw [← submatrix_mul _ _ _ e _ e.bijective,Matrix.mul_one]
    have he := submatrix_mul (1 : Matrix V V ℝ) M e id id Function.bijective_id
    rwa [Matrix.one_mul,submatrix_id_id] at he

theorem between {A B : Matrix V V ℝ} (D : Frame A I) (E : Frame B I)
    (h : D.val = E.val) : Nonempty (Switch A B) := by
  refine ⟨⟨E.U*D.Uᵀ,?_,?_,?_⟩⟩
  · rw [transpose_mul,transpose_transpose,← Matrix.mul_assoc,Matrix.mul_assoc D.U,
      E.orth,Matrix.mul_one,D.full]
  · rw [transpose_mul,transpose_transpose,← Matrix.mul_assoc,Matrix.mul_assoc E.U D.Uᵀ,
      D.orth,Matrix.mul_one,E.full]
  · have ha : D.Uᵀ * A = diagonal D.val * D.Uᵀ := by
      refine (congrArg (D.Uᵀ * ·) D.repr).trans ?_
      rw [Frame.block,← Matrix.mul_assoc,← Matrix.mul_assoc,D.orth,Matrix.one_mul]
    rw [← Matrix.mul_assoc,E.act,Matrix.mul_assoc _ D.Uᵀ A,ha,h,Matrix.mul_assoc]

theorem cospec {A B : Matrix V V ℝ} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hc : A.charpoly = B.charpoly) : Nonempty (Switch A B) :=
  between (canonical ha) (canonical hb) ((ha.eigenvalues_eq_eigenvalues_iff hb).mpr hc)

end Switch

end Reader
end ConnectedDS
