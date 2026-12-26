module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Positivity

public section
open Finset Real
noncomputable section
namespace ConnectedDS

/-- Primes up to a positive integer cutoff. -/
@[expose] def smallPrimes (P : ℕ) := (Ioc 0 P).filter Nat.Prime

@[expose] def primeWeight (P : ℕ) := ∑ p ∈ smallPrimes P, log p

theorem mem_smallPrimes {P p : ℕ} : p ∈ smallPrimes P ↔ p.Prime ∧ p ≤ P := by
  rw [smallPrimes, mem_filter, mem_Ioc]
  exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.pos,h.2⟩, h.1⟩⟩

theorem log_weight_le (n : ℕ) (s : Finset ℕ) :
    ∑ p ∈ s, (n.factorization p : ℝ) * log p ≤ log n := by
  let f := fun p => (n.factorization p : ℝ) * log p
  rw [Real.log_nat_eq_sum_factorization n, Finsupp.sum]
  calc
    _ ≤ ∑ p ∈ s ∪ n.factorization.support, f p := by
      apply sum_le_sum_of_subset_of_nonneg subset_union_left
      intro p _ _
      apply mul_nonneg (Nat.cast_nonneg _)
      rcases p.eq_zero_or_pos with rfl | hp
      · simp
      · exact Real.log_nonneg (by exact_mod_cast hp)
    _ = _ := by
      symm
      apply sum_subset subset_union_right
      intro p _ hp
      rw [Finsupp.notMem_support_iff.mp hp, Nat.cast_zero, zero_mul]

/-- A single prime works for the whole evaluation matrix. No primes
associated with the linear maps need be excluded because we interpolate
on the paired integral outputs themselves. -/
theorem small_valuation (n P : ℕ) (hP : 2 ≤ P) :
    ∃ p ≤ P, p.Prime ∧
      (n.factorization p : ℝ) * primeWeight P ≤ log n := by
  have h : (smallPrimes P).Nonempty :=
    ⟨2, mem_smallPrimes.mpr ⟨Nat.prime_two, hP⟩⟩
  obtain ⟨p,hp,hm⟩ := exists_min_image _ (fun p => n.factorization p) h
  obtain ⟨hpp,hpP⟩ := mem_smallPrimes.mp hp
  refine ⟨p,hpP,hpp,?_⟩
  rw [primeWeight, mul_sum]
  refine (sum_le_sum ?_).trans (log_weight_le n (smallPrimes P))
  intro q hq
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hm _ hq))
    (log_nonneg (by exact_mod_cast (mem_smallPrimes.mp hq).1.one_lt.le))

theorem valuation_le {P : ℕ} (hP : 2 ≤ P) {n : ℤ} (hn : n ≠ 0) :
    ∃ p ≤ P, p.Prime ∧ ∀ t : ℕ, (p : ℤ) ^ t ∣ n →
      (t : ℝ) * primeWeight P ≤ log |(n : ℝ)| := by
  obtain ⟨p,hp,hh,he⟩ := small_valuation n.natAbs P hP
  refine ⟨p,hp,hh,fun t ht => ?_⟩
  have hv : t ≤ n.natAbs.factorization p := by
    apply (hh.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hn)).mp
    simpa using Int.natAbs_dvd_natAbs.mpr ht
  have hw : 0 ≤ primeWeight P := Finset.sum_nonneg fun q hq =>
    log_nonneg (by exact_mod_cast (mem_smallPrimes.mp hq).1.one_lt.le)
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv) hw).trans ?_
  simpa [Nat.cast_natAbs] using he

end ConnectedDS
