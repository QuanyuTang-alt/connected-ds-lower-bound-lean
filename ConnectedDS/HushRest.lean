module

public import ConnectedDS.Hushed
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

theorem hush_equal (b : Fin B → L) (f : Site B R → ℝ)
    (hf : (fibre B R)ᵀ *ᵥ f = 0) :
    T.hushed a *ᵥ f = T.hushed b *ᵥ f := by
  funext x
  rw [mulVec,mulVec,dotProduct,dotProduct,Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro k _
  conv_lhs => rw [Fintype.sum_sum_type]
  conv_rhs => rw [Fintype.sum_sum_type]
  congr 1
  · apply sum_congr rfl
    intro z _
    rw [T.hub_col,T.hub_col]
    rcases x with ⟨j,z|⟨t,p⟩⟩ <;> rfl
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro s _
  rcases x with ⟨j,z|⟨r,p⟩⟩
  · apply sum_congr rfl
    intro q _
    rw [T.hub_row,T.hub_row];rfl
  simp only [T.hush_row]
  by_cases hm : T.mobile r s = true
  · by_cases he : j = k
    · subst k
      simp only [cell,signed,hm,ite_true,show delta j j = 1 by simp [delta],one_mul]
      apply cancel_block
      intro i
      have hh : basis j (.inr (s,i)) ⬝ᵥ f = 0 := congrFun hf (j,.inr (s,i))
      rw [dotProduct_comm,dot_basis_cell,div_eq_zero_iff] at hh
      rw [dotProduct_comm]
      exact hh.resolve_right (by norm_num)
    · simp [cell,signed,hm,delta,he]
  · simp [cell,signed,hm]

theorem hush_rest (b : Fin B → L) :
    T.hushed a * rest (T.bank a) = T.hushed b * rest (T.bank b) := by
  rw [T.bank_rest,T.bank_rest]
  have he : (fibre B R)ᵀ * rest (fibre B R) = 0 := by
    rw [rest,Matrix.mul_sub,← Matrix.mul_assoc (fibre B R)ᵀ,fibre_orth,Matrix.one_mul,
      Matrix.mul_one,sub_self]
  ext x y
  exact congrFun (T.hush_equal a b ((rest (fibre B R)).col y)
    (funext fun z => congrFun (congrFun he z) y)) x

theorem conjugate (b : Fin B → L) {U : Matrix (Modes B R) (Modes B R) ℝ} (hu : Rotation U)
    (hd : T.bankMatrix * U = U * T.bankMatrix) :
    Turn (T.hushed a) (T.hushed b) (blend (T.bank a) (T.bank b) U) :=
  blend_turn (T.hush_sector a) (T.hush_sector b) ((T.bank_rest a).trans (T.bank_rest b).symm)
    (T.hush_rest a b) hu hd

end Board

end Cells
end ConnectedDS
