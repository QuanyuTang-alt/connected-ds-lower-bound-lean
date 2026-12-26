module

public import ConnectedDS.Witness
public import ConnectedDS.PrimeWeight
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Positivity

public section
open Matrix Real
noncomputable section
namespace ConnectedDS
variable {ι J : Type} [Fintype ι] [DecidableEq ι]

theorem word_bound (x : J → ℤ) {H : ℝ} (hh : 1 ≤ H) (hx : ∀ j, |(x j : ℝ)| ≤ H)
    {w : List J} {d : ℕ} (hw : w.length ≤ d) :
    |((word w x : ℤ) : ℝ)| ≤ H ^ d := by
  refine le_trans ?_ (pow_le_pow_right₀ hh hw)
  clear hw
  induction w with
  | nil => simp
  | cons j w ih =>
    rw [word_cons, Int.cast_mul, abs_mul, List.length_cons, pow_succ']
    exact mul_le_mul (hx _) ih (abs_nonneg _) (zero_le_one.trans hh)

theorem int_det_bound {A : Matrix ι ι ℤ} {h : ℝ}
    (ha : ∀ i j, |(A i j : ℝ)| ≤ h) :
    |(A.det : ℝ)| ≤ (Nat.factorial (Fintype.card ι) : ℝ) * h ^ Fintype.card ι := by
  rw [Matrix.det_apply, Int.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have he (σ : Equiv.Perm ι) :
      |((Equiv.Perm.sign σ • ∏ i, A (σ i) i : ℤ) : ℝ)| ≤ h ^ Fintype.card ι := by
    have hm : (∏ i, |(A (σ i) i : ℝ)|) ≤ h ^ Fintype.card ι := by
      simpa using Finset.prod_le_prod₀ (s := Finset.univ)
        (fun i _ => abs_nonneg _) (fun i _ => ha (σ i) i)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h0 | h0 <;>
      simpa [h0, Units.smul_def, Finset.abs_prod] using hm
  simpa [Fintype.card_perm] using Finset.sum_le_sum
    (s := Finset.univ) (fun σ _ => he σ)

theorem log_int_det_bound {m d : ℕ} {A : Matrix ι ι ℤ} {H : ℝ}
    (hm : Fintype.card ι ≤ m) (hh : 1 ≤ H) (hn : A.det ≠ 0)
    (ha : ∀ i j, |(A i j : ℝ)| ≤ H ^ d) :
    log |(A.det : ℝ)| ≤ Fintype.card ι * (log ((m : ℝ) + 1) + d * log H) := by
  have hh' := zero_lt_one.trans_le hh
  have hf : (Nat.factorial (Fintype.card ι) : ℝ) ≤ ((m : ℝ) + 1) ^ Fintype.card ι := by
    exact_mod_cast (Nat.factorial_le_pow _).trans
      (Nat.pow_le_pow_left (Nat.le_succ_of_le hm) _)
  have he := (int_det_bound ha).trans (mul_le_mul_of_nonneg_right hf
    (pow_nonneg (pow_nonneg hh'.le _) _))
  refine (Real.log_le_log (abs_pos.mpr (Int.cast_ne_zero.mpr hn)) he).trans_eq ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  ring

end ConnectedDS
