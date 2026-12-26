module

public import ConnectedDS.Sector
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

@[expose] def spine (B : ℕ) (R : Type) : Matrix (Site B R) (Position B R) ℝ :=
  Matrix.of (fun x y => slab y.2 (delta y.1) (fun p => spin p/4) x)

theorem spine_solo (j : Fin B) (z : Solo) (y : Position B R) :
    spine B R (j,.inl z) y = 0 := rfl

theorem spine_cell (j : Fin B) (r : R) (p : Label) (y : Position B R) :
    spine B R (j,.inr (r,p)) y = delta y.2 r * (delta y.1 j * (spin p/4)) := rfl

variable [Fintype R]
theorem dot_slab (f : Site B R → ℝ) (r : R) (j : Fin B) (g : Label → ℝ) :
    f ⬝ᵥ slab r (delta j) g = (fun p => f (j,.inr (r,p))) ⬝ᵥ g := by
  rw [slab,dot_sheet,sum_eq_single_of_mem j (mem_univ _)]
  · simp [delta,dotProduct]
  · intro k _ hk; simp [delta,Ne.symm hk]

theorem dot_spine (f : Site B R → ℝ) (j : Fin B) (r : R) :
    f ⬝ᵥ (spine B R).col (j,r) = ((fun p => f (j,.inr (r,p))) ⬝ᵥ spin)/4 := by
  change f ⬝ᵥ slab r (delta j) (fun p => spin p/4) = _
  rw [dot_slab]
  simp only [dotProduct,div_eq_mul_inv,← mul_assoc,← sum_mul]

theorem spine_zero {f : Site B R → ℝ} (h : Balanced f) : (spine B R)ᵀ *ᵥ f = 0 := by
  funext y;rcases y with ⟨j,r⟩
  change (spine B R).col (j,r) ⬝ᵥ f = 0
  rw [dotProduct_comm,dot_spine,dotProduct_comm,h,zero_div]

theorem spine_orth : (spine B R)ᵀ * spine B R = 1 := by
  ext ⟨j,r⟩ ⟨k,s⟩
  change (spine B R).col (j,r) ⬝ᵥ (spine B R).col (k,s) = _
  rw [dot_spine,Matrix.one_apply]
  by_cases h : (j,r) = (k,s)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    simp only [Matrix.col,transpose_apply,spine_cell,delta,ite_true,one_mul]
    have he : (fun p => spin p/4) = (4:ℝ)⁻¹ • spin := by funext p;simp;ring
    rw [he,smul_dotProduct,spin_dot,smul_eq_mul];norm_num
  · rw [ite_eq_right h]
    by_cases hj : j = k
    · have hr : r ≠ s := fun e => h (by rw [e,hj])
      simp [Matrix.col,spine_cell,delta,hr]
    · simp [Matrix.col,spine_cell,delta,hj]

theorem spine_mul {I : Type} (A : Matrix (Position B R) I ℝ)
    (j : Fin B) (r : R) (p : Label) (y : I) :
    (spine B R * A) (j,.inr (r,p)) y = spin p/4 * A (j,r) y := by
  rw [Matrix.mul_apply,sum_eq_single_of_mem (j,r) (mem_univ _)]
  · simp [spine_cell,delta]
  · rintro ⟨k,s⟩ _ h
    by_cases he : k = j
    · have hr : s ≠ r := fun e => h (by rw [e,he])
      simp [spine_cell,delta,hr]
    · simp [spine_cell,delta,he]

namespace Board
variable (T : Board B R K L D) (a : Fin B → L)
@[expose] def signMatrix : Matrix (Position B R) (Position B R) ℝ :=
  Matrix.of fun x y => 4*T.signed a x y

theorem sector : Sector (T.net a) (spine B R) (T.signMatrix a) := by
  refine ⟨spine_orth,Matrix.ext fun i j => (T.net_simple a).symm j i,?_⟩
  ext x ⟨j,r⟩
  have hh : (T.net a * spine B R) x (j,r) =
      (T.net a x) ⬝ᵥ (spine B R).col (j,r) := rfl
  rw [hh,dot_spine]
  rcases x with ⟨k,z|⟨s,p⟩⟩
  · change (delta k j • joiner z) ⬝ᵥ spin / 4 = _
    rw [smul_dotProduct,joiner_spin,smul_zero,zero_div]
    simp [Matrix.mul_apply,spine_solo]
  · rw [spine_mul]
    change T.cell a (k,s) (j,r) p ⬝ᵥ spin / 4 = _
    rw [T.cell_dot,signMatrix,Matrix.of_apply]
    ring
end Board

end Cells
end ConnectedDS
