module

public import ConnectedDS.FormWitness
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Int
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace BinaryForm

theorem square_choice {p : ℕ} [Fact p.Prime] (hp : p%4 = 3) (d : ℕ) :
    IsSquare (d : ZMod p) ∨ IsSquare (-(d : ZMod p)) := by
  by_cases hs : IsSquare (d : ZMod p)
  · exact Or.inl hs
  right
  by_contra h
  have h₁ : legendreSym p (-1) = -1 := (legendreSym.eq_neg_one_iff p).mpr (by
    simp [ZMod.exists_sq_eq_neg_one_iff,hp])
  have h₂ : legendreSym p (d : ℤ) = -1 := (legendreSym.eq_neg_one_iff p).mpr (by simpa)
  have h₃ : legendreSym p (-(d : ℤ)) = -1 := (legendreSym.eq_neg_one_iff p).mpr (by simpa)
  rw [neg_eq_neg_one_mul,legendreSym.mul,h₁,h₂] at h₃
  norm_num at h₃

theorem exists_matches {d : ℕ} {u : ℤ} (hd : Odd d) (hu : IsUnit (u : ZMod d)) :
    ∃ a b c, Matches d u a b c := by
  have h0 : 0 < d := by obtain ⟨k,hk⟩ := hd;omega
  let _ : NeZero (d*4) := ⟨by omega⟩
  obtain ⟨x,hx,hc⟩ := progression hd hu
  obtain ⟨p,_,hp,he⟩ := Nat.forall_exists_prime_gt_and_eq_mod hx d
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨hu',hp'⟩ := hc p he
  have hp2 : Odd (p : ℤ) := by rw [Int.odd_iff];omega
  have ha : ((p : ℤ) : ZMod d) = -u := by simpa using hu'
  obtain ⟨b,hb⟩ : ∃ b : ZMod p, b*b = d ∨ b*b = -(d : ZMod p) := by
    rcases square_choice hp' d with ⟨b,hb⟩ | ⟨b,hb⟩
    · exact ⟨b,Or.inl hb.symm⟩
    · exact ⟨b,Or.inr hb.symm⟩
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective b
  obtain ⟨c,hc⟩ := plus_minus hb
  exact ⟨_,_,_,matching hu ha hp2 hc⟩

theorem binary_form {d : ℕ} {u : ℤ} (hd : Odd d) (hu : IsUnit (u : ZMod d)) :
    ∃ a b c, Matches d u a b c ∧ Odd a ∧ Even b ∧ Odd c ∧
      |a| ≤ 8*d ∧ |b| ≤ 8*d ∧ |c| ≤ 8*d :=
  bounded (exists_matches hd hu) hd

end BinaryForm
end ConnectedDS
