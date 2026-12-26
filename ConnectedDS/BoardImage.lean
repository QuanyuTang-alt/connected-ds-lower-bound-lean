module

public import ConnectedDS.Located
public import ConnectedDS.NetRows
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

variable (P : Marked X K) [Fintype X]

@[expose] def extMark (r : R) : X → ℝ :=
  match T.contact r with
  | none => 0
  | some (_,k) => P.cols.col k

theorem image_box (d : ℕ) (z : Solo) (f : Fin B → ℝ) :
    (T.model a P d).adj *ᵥ right X (box z f) = right X (T.net a *ᵥ box z f) := by
  rw [model,glue_image,T.core_adj]
  suffices (fun x => ∑ j, ind (∃ k, x ∈ P.sets k ∧ j ∈ (T.core a).sets k) * box z f j) = 0 by
    rw [this,map_zero,zero_add]
  funext x
  apply sum_eq_zero
  rintro ⟨j,t|⟨r,p⟩⟩ _
  · have hn : ¬ ∃ k, x ∈ P.sets k ∧ (j,.inl t) ∈ (T.core a).sets k := by
      rintro ⟨k,_,h⟩;exact h
    rw [ind_false hn,zero_mul]
  · rw [box,mul_zero]

theorem image_sheet (d : ℕ) (r : R) (f : Fin B → Label → ℝ) :
    (T.model a P d).adj *ᵥ right X (sheet r f) =
    left (Site B R) (match T.contact r with
      | none => 0
      | some (j,k) => f j lead • P.cols.col k) + right X (T.net a *ᵥ sheet r f) := by
  rw [model,glue_image,T.core_adj]
  congr 2
  funext x
  rw [show (∑ j, ind (∃ k, x ∈ P.sets k ∧ j ∈ (T.core a).sets k) * sheet r f j) =
    ∑ j, ∑ p, ind (∃ k, x ∈ P.sets k ∧ (T.contact r = some (j,k) ∧ p = lead)) * f j p from
    dot_sheet r f (fun j => ind (∃ k, x ∈ P.sets k ∧ j ∈ (T.core a).sets k))]
  cases hr : T.contact r with
  | none => simp [ind]
  | some y =>
    obtain ⟨j,k⟩ := y
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · rw [sum_eq_single_of_mem lead (mem_univ _)]
      · dsimp only
        rw [Pi.smul_apply,smul_eq_mul,col_eq]
        simp [mul_comm]
      · intro p _ hp; simp [hp]
    · intro j' _ hj; simp [Ne.symm hj]

theorem image_flat (d : ℕ) (r : R) (f : Label → ℝ) :
    (T.model a P d).adj *ᵥ right X (flat r f) =
    f lead • left (Site B R) (T.extMark P r) + right X (T.net a *ᵥ flat r f) := by
  rw [flat,slab,T.image_sheet,extMark]
  cases T.contact r <;> simp

end Board

end Cells
end ConnectedDS
