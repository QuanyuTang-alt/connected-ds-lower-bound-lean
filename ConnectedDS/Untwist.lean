module

public import ConnectedDS.Fibre
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Cells
variable {B d : ℕ} {R K L D X W : Type}

namespace Board
variable (T : Board B R K L D) (a : Fin B → L) [Fintype R]

@[expose] def untwist (l : L) : Equiv.Perm (Local R) :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr (T.perm l).symm (Equiv.refl _))

@[expose] def undo : Equiv.Perm (Modes B R) where
  toFun x := (x.1,T.untwist (a x.1) x.2)
  invFun x := (x.1,(T.untwist (a x.1)).symm x.2)
  left_inv x := by simp
  right_inv x := by simp

@[expose] def bank : Matrix (Site B R) (Modes B R) ℝ :=
  (fibre B R).submatrix id (T.undo a)

omit [Fintype R] in
theorem bank_side (j : Fin B) (i : Axis) :
    (T.bank a).col (j,.inl i) = basis j (.inl i) := rfl
omit [Fintype R] in
theorem bank_cell (j : Fin B) (r : R) (i : Axis) :
    (T.bank a).col (j,.inr (r,i)) = basis j (.inr ((T.perm (a j)).symm r,i)) := rfl

theorem bank_orth : (T.bank a)ᵀ * T.bank a = 1 := by
  ext x y
  have h := congrFun (congrFun (fibre_orth (B := B) (R := R)) (T.undo a x)) (T.undo a y)
  rw [Matrix.one_apply] at h ⊢
  simpa only [(T.undo a).injective.eq_iff,bank,Matrix.mul_apply,transpose_apply,
    submatrix_apply,id_eq] using h

theorem bank_perp : (spine B R)ᵀ * T.bank a = 0 := by
  ext x y
  exact congrFun (congrFun distinct_modes x) (T.undo a y)

theorem bank_rest : rest (T.bank a) = rest (fibre B R) := by
  have he : T.bank a * (T.bank a)ᵀ = fibre B R * (fibre B R)ᵀ := by
    ext x y
    exact Equiv.sum_comp (T.undo a) (fun z => fibre B R x z * fibre B R y z)
  rw [rest,rest,he]

@[expose] def localMatrix : Matrix (Local R) (Local R) ℝ :=
  Matrix.of fun z t => match z,t with
    | .inl i,.inl l => ind (i ≠ l)
    | .inl i,.inr (_,l) => 4*coeff*delta i l
    | .inr (_,i),.inl l => 4*coeff*delta i l
    | .inr (r,i),.inr (s,l) => T.pattern r s i * delta i l

@[expose] def bankMatrix : Matrix (Modes B R) (Modes B R) ℝ :=
  Matrix.of fun x y => delta x.1 y.1 * T.localMatrix x.2 y.2

theorem bank_mul (x : Site B R) (j : Fin B) (z : Local R) :
    (T.bank a * T.bankMatrix) x (j,z) =
    ∑ t : Local R, T.bank a x (j,t) * T.localMatrix t z := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,sum_eq_single_of_mem j (mem_univ _)]
  · simp [bankMatrix,delta]
  · intro k _ hk;simp [bankMatrix,delta,hk]

end Board

end Cells
end ConnectedDS
