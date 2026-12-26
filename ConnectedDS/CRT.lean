module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Border

/-- Simultaneous residues for distinct primes, including the parity
condition needed for the later graph construction. -/
theorem simultaneous {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (z : ∀ p, ZMod p) :
    ∃ a : ℤ, ∀ p ∈ s, (a : ZMod p) = z p := by
  let w (p : ℕ) := ∏ q ∈ s.erase p, q
  have hw (p) (hp : p ∈ s) : ∃ a : ℤ, (a : ZMod p) * (w p : ZMod p) = z p := by
    let _ : Fact p.Prime := ⟨hs p hp⟩
    have hn : (w p : ZMod p) ≠ 0 := by
      unfold w
      rw [Nat.cast_prod]
      apply Finset.prod_ne_zero_iff.mpr
      intro q hq
      obtain ⟨hne,hq'⟩ := Finset.mem_erase.mp hq
      rw [Ne,ZMod.natCast_eq_zero_iff]
      intro hd
      exact hne (((Nat.prime_dvd_prime_iff_eq (hs p hp) (hs q hq')).mp hd).symm)
    obtain ⟨a,ha⟩ := ZMod.intCast_surjective (z p / (w p : ZMod p))
    exact ⟨a,by rw [ha,div_mul_cancel₀ _ hn]⟩
  choose! a ha using hw
  refine ⟨∑ p ∈ s, a p * w p,fun p hp => ?_⟩
  rw [Int.cast_sum,Finset.sum_eq_single_of_mem p hp]
  · push_cast
    exact ha p hp
  · intro q hq hn
    have hd : p ∣ w q := Finset.dvd_prod_of_mem id (Finset.mem_erase.mpr ⟨Ne.symm hn,hp⟩)
    rw [Int.cast_mul,Int.cast_natCast,(ZMod.natCast_eq_zero_iff _ _).mpr hd,mul_zero]

theorem simultaneous_even {d : ℕ} (hd : Odd d) (z : ∀ p, ZMod p) :
    ∃ a : ℤ, Even a ∧ ∀ p ∈ d.primeFactors, (a : ZMod p) = z p := by
  have hs (p) (hp : p ∈ insert 2 d.primeFactors) : p.Prime := by
    rcases mem_insert.mp hp with rfl | h
    · exact Nat.prime_two
    · exact (Nat.mem_primeFactors.mp h).1
  obtain ⟨a,h⟩ := simultaneous hs (fun p => if p = 2 then 0 else z p)
  refine ⟨a,ZMod.intCast_eq_zero_iff_even.mp (by simpa using h 2 (mem_insert_self _ _)),
    fun p hp => ?_⟩
  have hn : p ≠ 2 := by
    intro he
    subst p
    exact (Nat.not_even_iff_odd.mpr hd) (even_iff_two_dvd.mpr (Nat.mem_primeFactors.mp hp).2.1)
  simpa [hn] using h p (mem_insert_of_mem hp)

end Border
end ConnectedDS
