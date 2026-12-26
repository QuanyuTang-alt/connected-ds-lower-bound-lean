module

public import ConnectedDS.RandomRectangle
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Module Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Chance
open Walks Krylov
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n L : ℕ}

omit [DecidableEq J] in
theorem bad_rectangle {A : J → I → Bool} (h : Full ZeroField (cols ℤ A))
    (hi : Fintype.card I ≤ 2^L) :
    ∃ s : Finset ℕ, s.card ≤ 2^(L+L) ∧
      ∀ p : ℕ, ∀ [Fact p.Prime], p ∉ s → Full (PrimeField p) (cols ℤ A) := by
  obtain ⟨f,hf⟩ := nonzero_square h
  let D := square (cols ℤ A) f
  have hd : D.det ≠ 0 := fun he => hf (by change (D.det:ZeroField) = 0;rw [he,Int.cast_zero])
  have hb (i j : I) : |(D i j : ℝ)| ≤ 2^0 := by
    simp only [D,square,of_apply,cols,bits,Function.comp_apply,digit]
    split <;> simp
  obtain ⟨s,hs,hp⟩ := prime_list hd (det_bit_bound le_rfl hb)
  rw [add_zero] at hs
  refine ⟨s,hs.trans (by rw [pow_add]; exact Nat.mul_le_mul hi hi),fun p _ hn => ?_⟩
  apply square_test (f := f)
  exact fun he => hn (hp p Fact.out ((CharP.intCast_eq_zero_iff (PrimeField p) p _).mp he))

@[expose] def Covers (F : Type) [Field F] (A B : J → I → Bool) :=
  Full F (cols ℤ A) ∨ Full F (cols ℤ B)

@[expose] def Universal (A B : J → I → Bool) :=
  Covers ZeroField A B ∧ ∀ (p : ℕ) [Fact p.Prime], Covers (PrimeField p) A B

theorem rare_universal (hi : Fintype.card I ≤ 2^L)
    (h : n+1+(L+L)+L+Fintype.card I ≤ Fintype.card J) :
    Rare (fun z : (J → I → Bool) × (J → I → Bool) => ¬Universal z.1 z.2) n := by
  let P (z : (J → I → Bool) × (J → I → Bool)) := Full ZeroField (cols ℤ z.1)
  have h1 : Rare (fun z => ¬P z) (n+1) := by
    rw [Rare,prob_prod]
    simp only [prob,P,mean_const]
    exact rare_full ZeroField hi (by omega : n+1+L+Fintype.card I ≤ Fintype.card J)
  have h2 : Rare (fun z => P z ∧ ¬Universal z.1 z.2) (n+1) := by
    apply Rare.fiber
    intro A
    by_cases ha : Full ZeroField (cols ℤ A)
    · obtain ⟨s,hs,hp⟩ := bad_rectangle ha hi
      refine rare_cover s hs (fun p B => ∃ _ : Fact p.Prime, ¬Full (PrimeField p) (cols ℤ B)) ?_ ?_
      · intro B hB
        by_contra! hn
        apply hB.2
        refine ⟨.inl ha,fun p hp' => ?_⟩
        by_cases he : p ∈ s
        · exact .inr (hn p he hp')
        · exact .inl (hp p he)
      intro p _
      by_cases he : Fact p.Prime
      · exact (rare_full (PrimeField p) hi h).mono (fun _ h => h.choose_spec) le_rfl
      · exact Rare.false_of_exclusion fun _ hh => he hh.choose
    · exact Rare.false_of_exclusion fun _ hh => ha hh.1
  exact (h1.or h2).mono (fun z hn => or_iff_not_imp_left.mpr (fun hp => ⟨not_not.mp hp,hn⟩)) le_rfl

end Chance
end ConnectedDS
