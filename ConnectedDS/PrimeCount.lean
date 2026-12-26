module

public import ConnectedDS.DetHeight
public import ConnectedDS.FiberCount
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Finset Matrix
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Walks
variable {I : Type} [Fintype I] [DecidableEq I] {m b : ℕ}

theorem primes_bound {d : ℤ} (hd : d ≠ 0) (hb : |(d:ℝ)| ≤ 2^b) :
    d.natAbs.primeFactors.card ≤ b := by
  have hp : d.natAbs ≤ 2^b := by exact_mod_cast (show (d.natAbs:ℝ) ≤ 2^b by simpa using hb)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
  refine le_trans ?_ ((Nat.le_of_dvd (Int.natAbs_pos.mpr hd) (Nat.prod_primeFactors_dvd _)).trans hp)
  rw [← prod_const]
  exact Finset.prod_le_prod (fun p h => (Nat.prime_of_mem_primeFactors h).two_le)

theorem det_bit_bound {A : Matrix I I ℤ} (hm : Fintype.card I ≤ m)
    (h : ∀ i j, |(A i j : ℝ)| ≤ 2^b) :
    |(A.det : ℝ)| ≤ (2:ℝ)^((m+b)*m) := by
  let n := Fintype.card I
  have hf : (n.factorial : ℝ) ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
  have hn : (n:ℝ) ≤ 2^m := by
    exact_mod_cast (show n ≤ 2^m from hm.trans ((Nat.le_succ _).trans (small_pow m)))
  apply (int_det_bound h).trans
  change (n.factorial:ℝ) * (2^b)^n ≤ _
  apply (mul_le_mul_of_nonneg_right hf (by positivity)).trans
  rw [pow_mul,pow_add,mul_pow]
  have h' : (1:ℝ) ≤ 2^m := by exact one_le_pow₀ (by norm_num)
  have h'' : (1:ℝ) ≤ 2^b := by exact one_le_pow₀ (by norm_num)
  exact mul_le_mul ((pow_le_pow_left₀ (Nat.cast_nonneg _) hn n).trans
    (pow_le_pow_right₀ h' hm)) (pow_le_pow_right₀ h'' hm) (by positivity) (by positivity)

theorem prime_list {d : ℤ} (hd : d ≠ 0) (hb : |(d:ℝ)| ≤ 2^b) :
    ∃ s : Finset ℕ, s.card ≤ b ∧ ∀ (p : ℕ), p.Prime → (p:ℤ) ∣ d → p ∈ s := by
  refine ⟨d.natAbs.primeFactors,primes_bound hd hb,fun p hp h => ?_⟩
  exact Nat.mem_primeFactors.mpr ⟨hp,by simpa using Int.natAbs_dvd_natAbs.mpr h,Int.natAbs_ne_zero.mpr hd⟩

end Walks
end ConnectedDS
