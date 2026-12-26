module

public import ConnectedDS.CellLabel
import Mathlib.Tactic.LinearCombination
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

set_option maxHeartbeats 600000 in
theorem wave_spin (i : Axis) : wave i ⬝ᵥ spin = 0 := by
  fin_cases i <;> norm_num [dotProduct,Fintype.sum_prod_type,Fintype.sum_bool,spin,wave,bit,tone]

set_option maxHeartbeats 1200000 in
theorem wave_aux (i : Axis) : aux1 ⬝ᵥ wave i = 0 ∧ aux2 ⬝ᵥ wave i = 0 ∧ aux3 ⬝ᵥ wave i = 0 := by
  fin_cases i <;>
    norm_num [dotProduct,Fintype.sum_prod_type,Fintype.sum_bool,aux1,aux2,aux3,wave,bit,tone]

set_option maxHeartbeats 1500000 in
theorem wave_dot (i j : Axis) : wave i ⬝ᵥ wave j = if i = j then 16 else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [dotProduct,Fintype.sum_prod_type,Fintype.sum_bool,wave,bit,tone]

theorem aux_prod (p : Label) : spin p * aux1 p * aux2 p = aux3 p := by
  unfold spin aux1 aux2 aux3
  linear_combination
    (wave 0 p * wave 2 p * wave 3 p * wave 1 p^2) * (wave_sq 0 p) +
    (wave 0 p * wave 2 p * wave 3 p) * (wave_sq 1 p)

theorem ord_prod (p : Label) : spin p * wave 0 p * wave 1 p = wave 2 p := by
  unfold spin
  linear_combination
    (wave 2 p * wave 1 p^2) * (wave_sq 0 p) +
    (wave 2 p) * (wave_sq 1 p)

theorem opposite (p : Label) : ∃ q, spin q = -spin p := by
  let q : Label := (!p.1,p.2)
  refine ⟨q,?_⟩
  change tone (!p.1) * wave 1 p * wave 2 p = -(tone p.1 * wave 1 p * wave 2 p)
  have ht : tone (!p.1) = -tone p.1 := by cases p.1 <;> norm_num [tone]
  rw [ht, neg_mul, neg_mul]

theorem two_opposite (p : Label) : ∃ q r, spin q = -spin p ∧ spin r = -spin p ∧ q ≠ r := by
  obtain ⟨q,hq⟩ := opposite p
  let r : Label := (q.1,q.2.1,q.2.2.1,!q.2.2.2)
  refine ⟨q,r,hq,hq,?_⟩
  intro h
  have he : q.2.2.2 = !q.2.2.2 := congrArg (fun z : Label => z.2.2.2) h
  cases hf : q.2.2.2 <;> simp [hf] at he

end Cells
end ConnectedDS
