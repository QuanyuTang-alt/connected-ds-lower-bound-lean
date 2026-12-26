module

public import ConnectedDS.RandomBits
public import ConnectedDS.RareCodes
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Polynomial Finset Module
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Krylov
open Chance Walks Patterns
variable {I J F : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Field F] {m n b a d L : ℕ} {G : SimpleGraph I} {S : Finset J}

@[expose] def cols (R : Type) [Zero R] [One R] (A : J → I → Bool) := fun j => bits R (A j)

theorem rare_sees [Fintype F] (hg : Uniform G a) (hf : Fintype.card F ≤ 2^L)
    (hs : n+L*(d+1)+L*(d*a) ≤ S.card) :
    Rare (fun A : J → I → Bool =>
      ¬ Sees (Walks.liftM F (G.adjMatrix ℤ)) (cols F A) S d) n := by
  let W := Walks.liftM F (G.adjMatrix ℤ)
  let P := fun (p : F[X]) (A : J → I → Bool) => p ≠ 0 ∧
    ∃ x, aeval W p *ᵥ x = 0 ∧ (∀ j ∈ S, cols F A j ⬝ᵥ x = 0) ∧ x ≠ 0
  apply Rare.mono (q := fun z => ∃ p : F[X], p.natDegree ≤ d ∧ P p z) (m := n) _ _ le_rfl
  · apply rare_poly hf P
    intro p hp
    by_cases hn : p = 0
    · exact Rare.false_of_exclusion (fun _ h => h.1 hn)
    let V := LinearMap.ker (aeval W p).mulVecLin
    have hv : finrank F V ≤ d*a := (poly_bound hg p hn).trans (Nat.mul_le_mul_right _ hp)
    have hc : (univ : Finset V).card ≤ 2^(L*(d*a)) := by
      rw [card_univ,← Nat.card_eq_fintype_card,Module.natCard_eq_pow_finrank (K := F),
        Nat.card_eq_fintype_card,pow_mul]
      exact (Nat.pow_le_pow_left hf _).trans (Nat.pow_le_pow_right (by positivity) hv)
    refine rare_cover univ hc (fun x A => (∀ j ∈ S, cols F A j ⬝ᵥ x.val = 0) ∧ x.val ≠ 0)
      (fun A he => ?_) ?_
    · obtain ⟨_,x,hx,hz,hne⟩ := he
      exact ⟨⟨x,hx⟩,mem_univ _,hz,hne⟩
    · intro x _
      by_cases hx : x.val = 0
      · exact Rare.false_of_exclusion (fun _ h => h.2 hx)
      exact (independent_dots hx S).mono (fun _ h => h.1) hs
  · intro A h
    unfold Sees at h
    push Not at h
    exact h

theorem vary_one (W : Matrix I I F) (P : F[X]) (R : J → F[X])
    (x : I → F) (j : J) :
    Rare (fun A : J → I → Bool =>
      aeval W P *ᵥ x + combination W (cols F A) R = 0) (aeval W (R j)).rank := by
  apply rare_update j
  intro A
  apply rare_affine
  intro u hu v hv
  have he := add_left_cancel (hu.trans hv.symm)
  unfold combination at he
  rw [← add_sum_erase _ _ (mem_univ j),← add_sum_erase _ (fun k =>
    aeval W (R k) *ᵥ cols F (Function.update A j v) k) (mem_univ j)] at he
  have ht : (∑ k ∈ univ.erase j, aeval W (R k) *ᵥ cols F (Function.update A j u) k) =
      ∑ k ∈ univ.erase j, aeval W (R k) *ᵥ cols F (Function.update A j v) k := by
    apply sum_congr rfl
    intro k hk
    simp only [cols,Function.update_of_ne (mem_erase.mp hk).1]
  rw [ht] at he
  simpa only [cols,Function.update_self] using add_right_cancel he

end Krylov
end ConnectedDS
