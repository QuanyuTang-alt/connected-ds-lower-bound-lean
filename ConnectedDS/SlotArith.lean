module

public import ConnectedDS.FixedLinks
public import ConnectedDS.KeyFlags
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

variable {B d g : ℕ} {I R C K : Type}

open Fixed
variable {n : ℕ} (j k : Fin B) (u v : Fin n)

abbrev lin (j : Fin B) (u : Fin n) := finProdFinEquiv (j,u)

theorem lin_zero : (lin j u).val = 0 ↔ j.val = 0 ∧ u.val = 0 := by
  change u.val + n*j.val = 0 ↔ _
  have hn : n ≠ 0 := Nat.ne_zero_of_lt u.isLt
  simp [hn,and_comm]

theorem lin_last : (lin j u).val + 1 = B*n ↔ j.val + 1 = B ∧ u.val + 1 = n := by
  change u.val + n*j.val + 1 = B*n ↔ _
  have h : n*(j.val+1) ≤ n*B := Nat.mul_le_mul_left _ j.isLt
  rw [Nat.mul_add,mul_one] at h
  rw [Nat.mul_comm B]
  by_cases he : j.val + 1 = B
  · have hp := congrArg (n * ·) he
    rw [Nat.mul_add,mul_one] at hp;omega
  have hl : n*(j.val+1) < n*B :=
    Nat.mul_lt_mul_of_pos_left (by omega) (Nat.zero_lt_of_lt u.isLt)
  rw [Nat.mul_add,mul_one] at hl
  omega

theorem lin_small {t : ℕ} (ht : t < n) :
    (lin j u).val = t ↔ j.val = 0 ∧ u.val = t := by
  change u.val + n*j.val = t ↔ _
  by_cases he : j.val = 0
  · simp [he]
  · have hh := Nat.le_mul_of_pos_right n (show j.val > 0 by omega)
    omega

theorem lin_succ : (lin k v).val + 1 = (lin j u).val ↔
    (j = k ∧ v.val + 1 = u.val) ∨ (j.val = k.val + 1 ∧ v.val+1 = n ∧ u.val = 0) := by
  change v.val + n*k.val + 1 = u.val + n*j.val ↔ _
  rcases lt_trichotomy j k with h|h|h
  · have hl : n*(j.val+1) ≤ n*k.val := Nat.mul_le_mul_left _ h
    rw [Nat.mul_add,mul_one] at hl;omega
  · subst k;omega
  · by_cases he : j.val = k.val + 1
    · rw [he,Nat.mul_add,mul_one];omega
    · have hh : n*(k.val+2) ≤ n*j.val := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add,mul_two] at hh;omega

theorem before_true {n : ℕ} (i t : Fin n) : before i = (t,true) ↔ i = t ∧ i.val = 0 := by
  rw [before];split <;> simp_all
theorem lin_eq : lin j u = lin k v ↔ j = k ∧ u = v := by
  rw [lin,lin,Equiv.apply_eq_iff_eq,Prod.mk.injEq]

end Cells
end ConnectedDS
