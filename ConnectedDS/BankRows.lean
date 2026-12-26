module

public import ConnectedDS.Untwist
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

omit [Fintype R] in
theorem bank_l (x : Site B R) (j : Fin B) (i : Axis) :
    T.bank a x (j,.inl i) = diffSide i (fun k => coeff * delta j k) x := rfl
omit [Fintype R] in
theorem bank_r (x : Site B R) (j : Fin B) (r : R) (i : Axis) :
    T.bank a x (j,.inr (r,i)) =
      slab ((T.perm (a j)).symm r) (delta j) (fun p => wave i p / 4) x := rfl
theorem bank_at_hub (k j : Fin B) (u : Fin 3) (z : Local R) :
    (T.bank a * T.bankMatrix) (k,.inl (.inl u)) (j,z) = 0 := by
  rw [T.bank_mul,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [T.bank_l,T.bank_r,slab,sheet,diffSide,box,side,delta]

theorem bank_at_side (k j : Fin B) (t : Axis) (b : Bool) (z : Local R) :
    (T.bank a * T.bankMatrix) (k,.inl (side t b)) (j,z) =
      tone b * (coeff * delta j k) * T.localMatrix (.inl t) z := by
  rw [T.bank_mul,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [T.bank_l,T.bank_r,diffSide_eq,slab,sheet,zero_mul,sum_const_zero,add_zero]
  rw [sum_eq_single_of_mem t (mem_univ _)]
  · simp [delta]
  · intro u _ h;simp [delta,h]

theorem bank_at_cell (k j : Fin B) (r : R) (p : Label) (z : Local R) :
    (T.bank a * T.bankMatrix) (k,.inr (r,p)) (j,z) =
      ∑ i, delta j k * (wave i p/4) * T.localMatrix (.inr (T.perm (a j) r,i)) z := by
  rw [T.bank_mul,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [T.bank_l,T.bank_r,diffSide,Pi.sub_apply,box,sub_self,zero_mul,sum_const_zero,zero_add]
  rw [sum_eq_single_of_mem (T.perm (a j) r) (mem_univ _)]
  · simp [slab,sheet,delta]
  · intro s _ hs;simp [slab,sheet,delta,(T.perm (a j)).symm_apply_eq,hs]

omit [Fintype R] in
theorem joiner_wave (i t : Axis) (b : Bool) :
    joiner (side t b) ⬝ᵥ wave i = 8 * tone b * delta t i := by
  have he : joiner (side t b) = (2:ℝ)⁻¹ • ((1:Label → ℝ) + tone b • wave t) := by
    funext p; change half t b p = _;simp [half_eq];ring
  rw [he,smul_dotProduct,add_dotProduct,smul_dotProduct,wave_dot]
  have hh : (1:Label → ℝ) ⬝ᵥ wave i = 0 := by simp [dotProduct,wave_sum]
  rw [hh]
  by_cases h : t = i <;> simp [h,delta]; ring

end Board

end Cells
end ConnectedDS
