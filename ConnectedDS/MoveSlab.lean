module

public import ConnectedDS.Shuffle
public import ConnectedDS.FibreOff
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
variable {B d : ℕ} {R K L D : Type} {a b : Fin B → L}
  {T : Board B R K L D} {u : Mirror (Fin B) (Fin B)}

variable [Fintype R]

theorem move_box {x : Fin B → ℝ} (hx : u.apply x = x) (z : Solo) :
    T.mover a b u *ᵥ box z x = box z x := by
  apply move_of rfl
  rintro (i|⟨s,i⟩)
  · have he (c : Fin B → L) :
        (fun j => box z x ⬝ᵥ (T.bank c).col (j,.inl i)) =
          (coeff * (delta z (side i true) - delta z (side i false))) • x := by
      funext j;rw [T.bank_side,dot_basis_side];simp [box];ring
    rw [he,he,map_smul,hx]
  · simp [T.bank_cell,dot_basis_cell,box];exact map_zero u.apply

theorem move_diff {x y : Fin B → ℝ} (hx : u.apply x = y) (i : Axis) :
    T.mover a b u *ᵥ diffSide i x = diffSide i y := by
  apply move_of ((rest_diff i x).trans (rest_diff i y).symm)
  rintro (t|⟨s,t⟩)
  · have he (c : Fin B → L) (f : Fin B → ℝ) :
        (fun j => diffSide i f ⬝ᵥ (T.bank c).col (j,.inl t)) =
          (2 * coeff * delta i t) • f := by
      funext j;rw [T.bank_side,dot_basis_side,diffSide_eq,diffSide_eq];simp [tone];ring
    rw [he,he,map_smul,hx]
  · simp [T.bank_cell,dot_basis_cell,diffSide,box];exact map_zero u.apply

theorem slab_bank (c : Fin B → L) (x : Fin B → ℝ) (r : R) (f : Label → ℝ) (s : R) (i : Axis) :
    (fun j => slab r x f ⬝ᵥ (T.bank c).col (j,.inr (s,i))) =
      (f ⬝ᵥ wave i / 4) • fun j => delta ((T.perm (c j)).symm s) r * x j := by
  funext j
  rw [T.bank_cell,dot_basis_cell]
  have he (t : R) : (fun p => slab r x f (j,.inr (t,p))) = (delta t r*x j) • f := by
    funext p;simp [slab,sheet,delta_symm t r];ring
  rw [he,smul_dotProduct,Pi.smul_apply,smul_eq_mul,smul_eq_mul];ring

theorem move_slab {x y : Fin B → ℝ} (hm : Masked T a b u x y) (r : R) (f : Label → ℝ)
    (ho : rest (fibre B R) *ᵥ slab r x f = rest (fibre B R) *ᵥ slab r y f) :
    T.mover a b u *ᵥ slab r x f = slab r y f := by
  apply move_of ho
  rintro (i|⟨s,i⟩)
  · simp [T.bank_side,dot_basis_side,slab,sheet];exact map_zero u.apply
  · rw [slab_bank,slab_bank,map_smul,hm.perm]

theorem move_plain (x : Fin B → ℝ) (r : R) :
    T.mover a b u *ᵥ slab r x 1 = slab r x 1 := by
  apply move_of rfl
  rintro (i|⟨s,i⟩)
  · simp [T.bank_side,dot_basis_side,slab,sheet];exact map_zero u.apply
  · rw [slab_bank,slab_bank]
    simp [dotProduct,wave_sum]

end Cells
end ConnectedDS
