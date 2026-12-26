module

public import ConnectedDS.BlindRank
public import ConnectedDS.PrimeCount
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Module
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Walks
variable {I K : Type} [Fintype I] {A : Matrix I I ℤ} {Y : K → I → ℤ} {m : ℕ}

theorem walk_bound (hA : ∀ i j, |(A i j : ℝ)| ≤ 1) (hm : Fintype.card I ≤ m)
    (hY : ∀ k i, |(Y k i : ℝ)| ≤ m) (d : ℕ) (k : K) (i : I) :
    |(walk A Y (d,k) i : ℝ)| ≤ (2^m:ℝ)^(d+1) := by
  have hm' : (m:ℝ) ≤ 2^m := by exact_mod_cast (show m ≤ 2^m by have := small_pow m;omega)
  induction d generalizing i with
  | zero => simpa [walk] using (hY k i).trans hm'
  | succ d ih =>
    rw [walk_succ A Y (d,k),mulVec,dotProduct, Int.cast_sum,pow_succ']
    apply (abs_sum_le_sum_abs _ _).trans
    have h (j : I) (_ : j ∈ univ) :
        |((A i j * walk A Y (d,k) j : ℤ) : ℝ)| ≤ (2^m:ℝ)^(d+1) := by
      rw [Int.cast_mul,abs_mul]
      exact (mul_le_mul (hA _ _) (ih j) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    apply (sum_le_sum h).trans
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hm).trans hm') (by positivity)

abbrev ZeroField := AlgebraicClosure ℚ

@[expose] def cost (m : ℕ) := (m + m*m)*m

theorem bad_marks [DecidableEq I] [Fintype K] (hs : Aᵀ = A) (hA : ∀ i j, |(A i j : ℝ)| ≤ 1)
    (hm : Fintype.card I ≤ m) (hY : ∀ k i, |(Y k i : ℝ)| ≤ m)
    (hg : Detects ZeroField A Y) :
    ∃ s : Finset ℕ, s.card ≤ cost m ∧
       ∀ (p : ℕ) [Fact p.Prime], p ∉ s → Detects (PrimeField p) A Y := by
  obtain ⟨f,hf⟩ := nonzero_square (hg.full hs)
  have hd : (square (short A Y) f).det ≠ 0 := fun h => hf (by rw [h,Int.cast_zero])
  have hb (i j : I) : |(square (short A Y) f i j : ℝ)| ≤ (2:ℝ)^(m*m) := by
    rw [pow_mul]
    apply (walk_bound hA hm hY (f j).1 (f j).2 i).trans
    exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (lt_of_lt_of_le (f j).1.isLt hm)
  obtain ⟨s,hc,hp⟩ := prime_list hd (det_bit_bound hm hb)
  refine ⟨s,hc,fun p hp' hn => Full.detects (square_test (f := f) ?_) hs⟩
  exact fun h => hn (hp p hp'.out ((CharP.intCast_eq_zero_iff (PrimeField p) p _).mp h))

end Walks
end ConnectedDS
