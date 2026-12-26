module

public import ConnectedDS.Aligned
public import Mathlib.Data.Fintype.Pi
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

abbrev Numbering (B d : ℕ) (R D : Type) [Fintype R] :=
  (Code R D d × Code R D d) → Fin (Fintype.card (Site B R) + 1)

namespace Board
variable (T : Board B R K L D) (a : Fin B → L)

@[expose] def number (d : ℕ) : Numbering B d R D := fun p =>
  ⟨Fintype.card ↥(T.aux a d p.1 ∩ T.aux a d p.2),Nat.lt_succ_of_le (Fintype.card_subtype_le _)⟩

theorem number_eq (i j : Code R D d) :
    ((T.number a d (i,j)).val : ℝ) = T.ink a d i ⬝ᵥ T.ink a d j := by
  simp only [number,Fintype.card_subtype,← sum_boole,dotProduct]
  apply sum_congr rfl
  intro x _
  rcases T.ink_binary a i x with h|h <;> rcases T.ink_binary a j x with g|g <;>
    simp [aux,h,g]

theorem stats {a b : Fin B → L} (he : T.number a d = T.number b d) : Stats T d a b := by
  intro i j;rw [← T.number_eq,← T.number_eq,he]

end Board

set_option synthInstance.maxSize 1024
theorem number_size [Fintype D] :
    Fintype.card (Numbering B d R D) =
      (Fintype.card (Site B R)+1) ^ (Fintype.card (Code R D d))^2 := by
  unfold Numbering
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,Fintype.card_prod,sq]

end Cells
end ConnectedDS
