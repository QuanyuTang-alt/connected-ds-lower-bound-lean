module

public import ConnectedDS.ReaderSizes
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Finset Real
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Reader

variable {K : Type} [Fintype K] [DecidableEq K] {x n : ℝ}

namespace Dial
set_option linter.unusedSectionVars false

abbrev Row (K : Type) := (Fin 51 × Option K) × Bool
abbrev Spot (K : Type) := Row K × K

@[expose] def num (i : K) := ((Fintype.equivFin K) i).val
@[expose] def code : Option K → ℕ
  | none => 0
  | some i => num i + 1
@[expose] def phase (a : Fin 51 × Option K) :=
  a.1.val * (Fintype.card K + 1) + code a.2
@[expose] def hand (b : Option K) (i : K) := 8*num i + if b = some i then 1 else 0

@[expose] def firstRow (K : Type) : Row K := ((0,none),false)
@[expose] def sample (b : Option K) (j : Fin 51) : Row K := ((j,b),false)

theorem num_lt (i : K) : num i < Fintype.card K := (Fintype.equivFin K i).isLt
theorem num_inj : Function.Injective (num (K := K)) :=
  fun _ _ h => (Fintype.equivFin K).injective (Fin.ext h)

theorem code_le (b : Option K) : code b ≤ Fintype.card K := by
  cases b with
  | none => exact Nat.zero_le _
  | some i => exact num_lt i

theorem code_inj : Function.Injective (code (K := K)) := by
  intro a b h
  cases a <;> cases b <;> simp [code,num_inj.eq_iff] at *
  exact h

theorem phase_lt (a : Fin 51 × Option K) :
    phase a < 51*(Fintype.card K+1) := by
  have := Nat.mul_le_mul_right (Fintype.card K+1) (show a.1.val ≤ 50 by omega)
  unfold phase
  have := code_le a.2
  omega

theorem phase_strict {a b : Fin 51 × Option K} (h : a.1 < b.1) :
    phase a < phase b := by
  have := Nat.mul_le_mul_right (Fintype.card K+1) (show a.1.val+1 ≤ b.1.val from h)
  rw [Nat.add_mul,Nat.one_mul] at this
  unfold phase
  have := code_le a.2
  omega

theorem phase_inj : Function.Injective (phase (K := K)) := by
  intro a b h
  rcases lt_trichotomy a.1 b.1 with hl|hl|hl
  · exact (phase_strict hl).ne h |>.elim
  · refine Prod.ext hl (code_inj ?_)
    rw [phase,phase,hl] at h
    exact Nat.add_left_cancel h
  · exact (phase_strict hl).ne h.symm |>.elim

theorem hand_le (b : Option K) (i : K) : hand b i ≤ 8*Fintype.card K := by
  have := num_lt i
  unfold hand;split <;> omega

theorem hand_rise (b : Option K) {i j : K} (h : num i < num j) :
    hand b i + 7 ≤ hand b j := by
  unfold hand
  split_ifs <;> omega

theorem hand_apart (b : Option K) {i j : K} (h : j ≠ i) :
    7 ≤ |(hand b i:ℝ) - hand b j| := by
  rcases lt_or_gt_of_ne (num_inj.ne h) with hu|hu
  · have hh : (hand b j:ℝ)+7 ≤ hand b i := by exact_mod_cast hand_rise b hu
    exact le_abs.mpr (Or.inl (by linarith))
  have hh : (hand b i:ℝ)+7 ≤ hand b j := by exact_mod_cast hand_rise b hu
  exact le_abs.mpr (Or.inr (by linarith))

@[expose] def size (y : ℕ) (l : Spot K) : ℕ :=
  y^1950 + phase l.1.1 * y^1730 + (if l.1.2 then y^1710 else 0) +
    y^1680 * hand l.1.1.2 l.2

theorem card : Fintype.card (Spot K) = 51*(Fintype.card K + 1)*2*Fintype.card K := by
  simp [Spot,Row,Fintype.card_option]

end Dial

end Reader
end ConnectedDS
