module

public import ConnectedDS.ModularBorder
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Border
variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℤ} {x : I → ℤ}

theorem good_exists (hs : Aᵀ = A) (ho : Odd (modulus A)) :
    ∃ x : I → ℤ, Good A x ∧ (∀ i, Even (x i)) ∧ Short A x := by
  have hh (p) (hp : p ∈ (modulus A).primeFactors) :
      ∃ z : I → ZMod p, ∃ v, reduceM p A *ᵥ v = 0 ∧ v ⬝ᵥ z ≠ 0 := by
    have hprime := (Nat.mem_primeFactors.mp hp).1
    let _ : Fact p.Prime := ⟨hprime⟩
    obtain ⟨v,hv,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
      ((reduce_singular p).mpr (Nat.mem_primeFactors.mp hp).2.1)
    obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
    exact ⟨Pi.single i 1,v,hz,by simpa⟩
  choose! z hz using hh
  choose v he hv using fun i => simultaneous_even ho (fun p => z p i)
  have hn : modulus A ≠ 0 := by obtain ⟨k,hk⟩ := ho;omega
  obtain ⟨w,hw⟩ := shorten (A := A) (by simpa [modulus] using hn) v
  refine ⟨_,?_,even_corrected he w,hw⟩
  intro p hp hd
  have hpm := hp.out.mem_primeFactors hd hn
  apply hit_short hs
  rw [show reduceV p v = z p from funext (fun i => hv i p hpm)]
  exact hz p hpm

theorem Good.drop (hh : Good A x) (hs : Aᵀ = A) (p : ℕ) [Fact p.Prime]
    (hd : p ∣ modulus A) (a : ℤ) :
    nullity (reduceM p (oneMore A x a)) < nullity (reduceM p A) := by
  rw [reduce_one]
  exact (hh p hd).drop (reduce_symm p hs) _

theorem Good.improve (hh : Good A x) (hs : Aᵀ = A) {m : ℕ} (hn : 1 ≤ m)
    (hb : MaxNull A (m+1)) : MaxNull (oneMore A x 1) m := by
  intro p hp
  by_cases hd : p ∣ modulus A
  · exact Nat.le_of_lt_succ ((hh.drop hs p hd 1).trans_le (hb p))
  · have he : nullity (reduceM p A) = 0 :=
      null_det.mpr (fun h => hd ((reduce_singular p).mp h))
    rw [reduce_one]
    exact (null_up _ _ _).trans (by omega)

theorem grow_odd (ha : Odd (modulus A)) (he : ∀ i, Even (x i)) :
    Odd (modulus (oneMore A x 1)) := by
  rw [modulus_odd,← ZMod.intCast_eq_one_iff_odd,← reduce_det,reduce_one]
  rw [modulus_odd,← ZMod.intCast_eq_one_iff_odd,← reduce_det] at ha
  have hz : reduceV 2 x = 0 := funext fun i => (he i).intCast_zmod_two
  have hz' : replicateCol Unit (reduceV 2 x) = 0 := by rw [hz];rfl
  rw [oneMore,grow,hz',det_fromBlocks_zero₁₂,ha,one_mul,Matrix.det_unique]
  exact Int.cast_one

end Border
end ConnectedDS
