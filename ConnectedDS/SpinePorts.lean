module

public import ConnectedDS.Spine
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
variable {B : ℕ} {R K L D : Type}

theorem balanced_box (z : Solo) (f : Fin B → ℝ) : Balanced (R := R) (box z f) := by
  intro j r; simp [box]
theorem balanced_slab (r : R) (f : Fin B → ℝ) {g : Label → ℝ}
    (h : spin ⬝ᵥ g = 0) : Balanced (slab r f g) := by
  intro j s
  change spin ⬝ᵥ (delta r s • (f j • g)) = _
  rw [dotProduct_smul,dotProduct_smul,h,smul_zero,smul_zero]

theorem Balanced.add {f g : Site B R → ℝ} (h : Balanced f) (h' : Balanced g) : Balanced (f+g) := by
  intro j r
  change spin ⬝ᵥ ((fun p => f (j,.inr (r,p))) + fun p => g (j,.inr (r,p))) = _
  rw [dotProduct_add,h,h',add_zero]

theorem balanced_side (i : Axis) (f : Fin B → ℝ) : Balanced (R := R) (chooseSide i f) :=
  (balanced_box _ _).add (balanced_box _ _)

theorem Board.balanced (T : Board B R K L D) (a : Fin B → L) (d : ℕ) (c : Code R D d) :
    Balanced (T.ink a d c) := by
  rcases c with t|⟨e,t⟩|⟨t,m,k⟩|⟨e,r,p,n⟩|⟨i,h⟩|⟨i,h,r⟩|⟨h,l,b⟩
  · exact (Comparison.role_static _).1
  · exact (Comparison.zone_static _ _).1
  · intro j r;simp [Board.ink,stamp,tag,role,kind,dotProduct,← sum_mul,spin_sum]
  · rw [Board.ink];split
    · rename_i h;exact balanced_slab _ _ (pair_spin h)
    · intro j r;simp
  · exact balanced_side _ _
  · rw [Board.ink,half_decomp]
    exact (balanced_slab _ _ (by rw [dotProduct_comm,half_spin])).add
      (balanced_slab _ _ (by rw [dotProduct_comm,wave_spin]))
  · exact balanced_side _ _

namespace Board
variable (T : Board B R K L D) (a : Fin B → L) [Fintype R]

@[expose] def leads : Matrix (Position B R) K ℝ :=
  Matrix.of fun x k => ind (T.contact x.2 = some (x.1,k))

theorem spine_ports : (spine B R)ᵀ * (T.core a).cols = ((4:ℝ)⁻¹) • T.leads := by
  ext ⟨j,r⟩ k
  change (spine B R).col (j,r) ⬝ᵥ (T.core a).cols.col k = _
  rw [dotProduct_comm,dot_spine]
  have he : (fun p => (T.core a).cols.col k (j,.inr (r,p))) =
      ind (T.contact r = some (j,k)) • delta lead := by
    funext p; rw [col_eq,Pi.smul_apply,smul_eq_mul]
    change ind (T.contact r = some (j,k) ∧ p = lead) = _
    rw [← ind_mul,delta_symm]
    rfl
  rw [he,smul_dotProduct,delta_dot,spin_lead,smul_eq_mul,Matrix.smul_apply,
    smul_eq_mul,leads,Matrix.of_apply]
  ring

end Board

end Cells
end ConnectedDS
