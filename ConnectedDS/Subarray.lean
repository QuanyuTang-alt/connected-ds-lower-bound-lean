module

public import ConnectedDS.EveryField
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Finset Matrix
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Chance
open Walks Krylov
variable {I J X Y D F : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype D] [Nonempty D]
  [Field F] {n L : ℕ}

theorem subarray {e : X × Y → I × J} (he : Function.Injective e)
    {P : (X → Y → D) → Prop} (h : Rare P n) :
    Rare (fun A : I → J → D => P (fun i j => A (e (i,j)).1 (e (i,j)).2)) n := by
  rw [← rare_iff_equiv (Equiv.curry I J D)]
  exact rare_restrict he ((rare_iff_equiv (Equiv.curry X Y D) _).mpr h)

omit [DecidableEq J] in
theorem full_change {K : Type} [Field K] (p : ℕ) [CharP F p] [CharP K p]
    {A : J → I → ℤ} (h : Full K A) : Full F A := by
  obtain ⟨f,hf⟩ := nonzero_square h
  apply square_test (f := f)
  rw [Ne,CharP.intCast_eq_zero_iff F p]
  rwa [Ne,CharP.intCast_eq_zero_iff K p] at hf

omit [DecidableEq J] in
theorem Universal.all {A B : J → I → Bool} (h : Universal A B) (F : Type) [Field F] :
    Covers F A B := by
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hp|hz
  · let _ : Fact (ringChar F).Prime := ⟨hp⟩
    exact (h.2 (ringChar F)).imp (full_change (ringChar F)) (full_change (ringChar F))
  · let _ : CharP F 0 := hz ▸ (inferInstance : CharP F (ringChar F))
    exact h.1.imp (full_change 0) (full_change 0)

theorem rare_rows (hi : Fintype.card I ≤ 2^L)
    (h : n+1+(L+L)+L+Fintype.card I ≤ Fintype.card J) :
    Rare (fun A : J ⊕ J → I → Bool => ¬∀ (F : Type) (_ : Field F), Full F (cols ℤ A)) n := by
  let e := Equiv.sumArrowEquivProdArrow J J (I → Bool)
  apply ((rare_iff_equiv e _).mpr (rare_universal hi h)).mono _ le_rfl
  intro A hA hu
  apply hA
  intro F hF
  let _ := hF
  intro x hx
  rcases hu.all F with hh|hh
  · exact hh x fun i => hx (.inl i)
  · exact hh x fun i => hx (.inr i)

end Chance
end ConnectedDS
