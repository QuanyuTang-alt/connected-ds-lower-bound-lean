module

public import ConnectedDS.Weighing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Fixed
variable {n : ℕ}

abbrev Slot (n : ℕ) := Fin n × Bool

@[expose] def after (i : Fin n) : Slot n := (i,false)
@[expose] def before (i : Fin n) : Slot n :=
  if h : i.val = 0 then (i,true) else (⟨i.val-1,by omega⟩,false)

@[simp] theorem after_eq {i j : Fin n} : after i = after j ↔ i = j := by
  simp [after]

@[simp] theorem before_eq {i j : Fin n} : before i = before j ↔ i = j := by
  refine ⟨fun h => ?_, fun h => congrArg before h⟩
  unfold before at h
  split_ifs at h <;> simp [Prod.mk.injEq,Fin.ext_iff] at h <;> omega

@[simp] theorem after_before {i j : Fin n} : after i = before j ↔ i.val+1 = j.val := by
  unfold after before
  split <;> simp [Fin.ext_iff] <;> omega

@[simp] theorem before_after {i j : Fin n} : before i = after j ↔ j.val+1 = i.val :=
  eq_comm.trans after_before

@[expose] def incident (i : Fin n) : Slot n → ℝ :=
  Pi.single (after i) 1 + Pi.single (before i) 1

theorem incident_signed (i : Fin n) (c : Slot n) : SignValue (incident i c) := by
  simp only [incident,Pi.add_apply,Pi.single_apply]
  split_ifs with ha hb
  · exact False.elim (by have := after_before.mp (ha.symm.trans hb); omega)
  all_goals norm_num [SignValue]

theorem incident_dot (i j : Fin n) :
    incident i ⬝ᵥ incident j =
      (if i = j then 2 else 0) +
        (if i.val+1 = j.val ∨ j.val+1 = i.val then 1 else 0) := by
  simp only [incident,add_dotProduct,dotProduct_add,single_dotProduct,Pi.single_apply,
    after_before,before_after,after_eq,before_eq,one_mul]
  split_ifs <;> first | norm_num; done | omega

/-- One column per incidence, repeated three times. -/
@[expose] def path (n : ℕ) : Matrix (Fin n) (Slot n × Fin 3) ℝ :=
  Matrix.of fun i c => incident i c.1

theorem path_gram (i j : Fin n) :
    (path n * (path n)ᵀ) i j = 3 * ((if i = j then 2 else 0) +
      (if i.val+1 = j.val ∨ j.val+1 = i.val then 1 else 0)) := by
  rw [← incident_dot, Matrix.mul_apply, Fintype.sum_prod_type]
  simp [path, dotProduct, mul_sum]

end Fixed
end ConnectedDS
