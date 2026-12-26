module

public import ConnectedDS.Weighing
public import ConnectedDS.InputRecovery
public import ConnectedDS.Moments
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

abbrev Label := Bool × Bool × Bool × Bool
abbrev Axis := Fin 4
@[expose] def bit (p : Label) : Axis → Bool
  | 0 => p.1
  | 1 => p.2.1
  | 2 => p.2.2.1
  | 3 => p.2.2.2

@[expose] def tone (u : Bool) : ℝ := if u then 1 else -1
@[expose] def wave (i : Axis) (p : Label) : ℝ := tone (bit p i)
@[expose] def spin (p : Label) := wave 0 p * wave 1 p * wave 2 p
@[expose] def aux1 (p : Label) := wave 3 p * wave 0 p
@[expose] def aux2 (p : Label) := wave 0 p * wave 1 p
@[expose] def aux3 (p : Label) := wave 3 p * wave 0 p * wave 2 p
@[expose] def lead : Label := (true,true,true,true)

theorem bit_inj {p q : Label} (h : ∀ i, bit p i = bit q i) : p = q :=
  Prod.ext (h 0) (Prod.ext (h 1) (Prod.ext (h 2) (h 3)))

theorem label_count : Fintype.card Label = 16 := by simp [Label]
theorem tone_cases (u : Bool) : tone u = 1 ∨ tone u = -1 := by cases u <;> simp [tone]
theorem tone_inj : Function.Injective tone := by
  rintro (_|_) (_|_) <;> norm_num [tone]
theorem wave_inj {p q : Label} (h : ∀ i, wave i p = wave i q) : p = q :=
  bit_inj (fun i => tone_inj (h i))
theorem spin_lead : spin lead = 1 := by norm_num [spin,wave,tone,bit,lead]
theorem wave_cases (i : Axis) (p : Label) : wave i p = 1 ∨ wave i p = -1 :=
  tone_cases _

theorem mul_sign {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a*b = 1 ∨ a*b = -1 := by rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num

theorem spin_cases (p : Label) : spin p = 1 ∨ spin p = -1 :=
  mul_sign (mul_sign (wave_cases _ _) (wave_cases _ _)) (wave_cases _ _)

theorem spin_sq (p : Label) : spin p * spin p = 1 := by
  rcases spin_cases p with h|h <;> rw [h] <;> norm_num

theorem wave_sq (i : Axis) (p : Label) : wave i p * wave i p = 1 := by
  rcases wave_cases i p with h|h <;> rw [h] <;> norm_num

theorem spin_sum : ∑ p, spin p = 0 := by
  norm_num [Fintype.sum_prod_type,Fintype.sum_bool,spin,wave,bit,tone]

theorem aux_sum : (∑ p, aux1 p) = 0 ∧ (∑ p, aux2 p) = 0 ∧ (∑ p, aux3 p) = 0 := by
  norm_num [Fintype.sum_prod_type,Fintype.sum_bool,aux1,aux2,aux3,wave,bit,tone]

theorem wave_sum (i : Axis) : ∑ p, wave i p = 0 := by
  fin_cases i <;> norm_num [Fintype.sum_prod_type,Fintype.sum_bool,wave,bit,tone]

theorem spin_dot : spin ⬝ᵥ spin = 16 := by
  simp only [dotProduct,spin_sq,sum_const,card_univ,label_count,nsmul_eq_mul,Nat.cast_ofNat,mul_one]

theorem aux_spin : aux1 ⬝ᵥ spin = 0 ∧ aux2 ⬝ᵥ spin = 0 ∧ aux3 ⬝ᵥ spin = 0 := by
  norm_num [dotProduct,Fintype.sum_prod_type,Fintype.sum_bool,aux1,aux2,aux3,spin,wave,bit,tone]

end Cells
end ConnectedDS
