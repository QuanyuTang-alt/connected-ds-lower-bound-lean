module

public import ConnectedDS.Sheet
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

theorem box_top (j : Fin B) (z t : Solo) (f : Fin B → ℝ) :
    (T.net a *ᵥ box t f) (j,.inl z) = ∑ k, road z t j k * f k :=
  dot_box t f (T.net a (j,.inl z))

theorem box_cell (j : Fin B) (r : R) (p : Label) (z : Solo) (f : Fin B → ℝ) :
    (T.net a *ᵥ box z f) (j,.inr (r,p)) = joiner z p * f j := by
  rw [mulVec,dot_box]
  simp [net,wire,delta,ite_mul]

theorem whole_top (j : Fin B) (z t : Solo) :
    (T.net a *ᵥ role (.inl t)) (j,.inl z) = ∑ k, road z t j k := by
  rw [role_box,T.box_top];simp
theorem whole_cell (j : Fin B) (r : R) (p : Label) (z : Solo) :
    (T.net a *ᵥ role (.inl z)) (j,.inr (r,p)) = joiner z p := by
  rw [role_box,T.box_cell];simp

theorem whole_static (t : Solo) : Static (T.net a *ᵥ role (.inl t)) := by
  constructor
  · intro j r
    simp only [T.whole_cell,dotProduct_comm spin,joiner_spin]
  · rintro j k he (z|⟨r,p⟩)
    · rw [T.whole_top,T.whole_top]
      exact road_steady z t j k (region_eq T.many he)
    · rw [T.whole_cell,T.whole_cell]

theorem sheet_top (j : Fin B) (z : Solo) (r : R) (f : Fin B → Label → ℝ) :
    (T.net a *ᵥ sheet r f) (j,.inl z) = joiner z ⬝ᵥ f j := by
  rw [mulVec,dot_sheet,sum_eq_single_of_mem j (mem_univ _)]
  · simp [net,wire,delta,dotProduct]
  · intro k _ h; simp [net,wire,delta,Ne.symm h]

theorem flat_top (j : Fin B) (z : Solo) (r : R) (f : Label → ℝ) :
    (T.net a *ᵥ flat r f) (j,.inl z) = joiner z ⬝ᵥ f := by
  rw [flat,slab,T.sheet_top];simp

theorem flat_row (j : Fin B) (s : R) (p : Label) (r : R) (f : Label → ℝ) :
    (T.net a *ᵥ flat r f) (j,.inr (s,p)) =
      if T.mobile s r then block true (T.value s r (a j)) p ⬝ᵥ f
      else ∑ k, block false (T.const s r j k) p ⬝ᵥ f := by
  rw [flat,slab,mulVec,dot_sheet]
  split
  · rename_i h
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · simp [net,wire,cell,h,dotProduct,delta]
    · intro k _ hk; simp [net,wire,cell,h,delta,Ne.symm hk]
  · rename_i h
    simp [net,wire,cell,h,dotProduct]

end Board

end Cells
end ConnectedDS
