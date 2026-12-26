module

public import ConnectedDS.Rates
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Module
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Input
open Chance Walks Krylov
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] {r l : ℕ}
  {G : SimpleGraph I} {σ τ : Toss I r} {t : F} {x : Vertex I r → F}

variable {k K m H : ℕ}

@[expose] def smallMode (k : ℕ) (c : Mode) := Quick k c ∧ Slow (k+1) c
@[expose] def highMode (K : ℕ) (c : Mode) := ¬Slow K c
@[expose] def ordinary (c : Mode) := c.1 = none

theorem cover_modes (K : ℕ) (c : Mode) :
    (∃ k < K, smallMode k c) ∨ highMode K c ∨ K = 0 := by
  induction K with
  | zero => exact .inr (.inr rfl)
  | succ K ih =>
    by_cases ht : Slow (K+1) c
    · left
      rcases ih with ⟨k,hk,h⟩|h|h
      · exact ⟨k,by omega,h⟩
      · exact ⟨K,by omega,.inr h,ht⟩
      · exact ⟨K,by omega,.inl h,ht⟩
    · exact .inr (.inl ht)

@[expose] def part (p : ℕ) (f : ∀ d : Character, Finset (Coef d)) : Finset Mode :=
  if hp : p.Prime then (f (some ⟨p,hp⟩)).image (Sigma.mk (some ⟨p,hp⟩)) else ∅

theorem collect {s : Finset ℕ} (f : ∀ d : Character, Finset (Coef d))
    (h : ∀ d, (f d).card ≤ m) :
    ∃ T : Finset Mode, T.card ≤ s.card*m ∧
      ∀ p : {p : ℕ // p.Prime}, p.val ∈ s → ∀ t ∈ f (some p), (⟨some p,t⟩ : Mode) ∈ T := by
  refine ⟨s.biUnion (fun i => part i f),card_biUnion_le.trans ?_,?_⟩
  · rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro p _
    unfold part
    split
    · exact card_image_le.trans (h _)
    · simp
  · intro p hp t ht
    apply mem_biUnion.mpr
    refine ⟨p.val,hp,?_⟩
    rw [part,dite_eq_left p.2]
    exact mem_image_of_mem _ ht

theorem small_list (k : ℕ) :
    ∃ T : Finset Mode, T.card ≤ 2^(8*k+32) ∧ ∀ c, smallMode k c → c ∈ T := by
  let q := freq (k+1)
  have hq : q+1 ≤ 2^(2*k+8) := by
    rw [show 2*k+8 = 2*(k+1)+5+1 by omega,pow_succ]
    have hh : 0 < q := freq_pos _
    change q+1 ≤ q*2
    omega
  obtain ⟨T,hc,hm⟩ := collect (s := range (q+1))
    (fun d => low (Coef d) q) (m := (q+1)^3) (fun d => low_count)
  rw [card_range] at hc
  refine ⟨T,hc.trans ?_,?_⟩
  · rw [← pow_succ',show 8*k+32 = (2*k+8)*4 by omega,pow_mul]
    exact Nat.pow_le_pow_left hq _
  · rintro ⟨_|p,t⟩ h
    · exact False.elim h.2
    · exact hm p (mem_range.mpr (Nat.lt_succ_of_le h.2.1)) t h.2.2

variable {A : Matrix I I ℤ} {W : Finset (I → ℤ)}

theorem ordinary_list (hm : Fintype.card I ≤ m) :
    ∃ T : Finset Mode, T.card ≤ m ∧
      ∀ c, ordinary c → 0 < left A c.2 W → c ∈ T := by
  refine ⟨(roots (Coef none) A).image (Sigma.mk none),
    card_image_le.trans (roots_card.trans hm),?_⟩
  rintro ⟨_|p,t⟩ h hl
  · exact mem_image_of_mem _ (in_roots hl)
  · cases h

theorem high_list (hm : Fintype.card I ≤ m)
    (h : ∃ s : Finset ℕ, s.card ≤ cost m ∧
       ∀ (p : ℕ) [Fact p.Prime], p ∉ s → ∀ t : PrimeField p, left A t W ≤ H)
    (hz : ∀ t : ZeroField, left A t W ≤ H) :
    ∃ T : Finset Mode, T.card ≤ cost m*m ∧ ∀ c : Mode, H < left A c.2 W → c ∈ T := by
  obtain ⟨s,hs,hp⟩ := h
  obtain ⟨T,hc,ht⟩ := collect (s := s) (fun d => roots (Coef d) A)
    (m := m) (fun d => roots_card.trans hm)
  refine ⟨T,hc.trans (Nat.mul_le_mul_right _ hs),?_⟩
  rintro ⟨_|p,t⟩ hl
  · exact False.elim (not_lt_of_ge (hz t) hl)
  · apply ht p _ t (in_roots ((Nat.zero_le H).trans_lt hl))
    let _ : Fact p.val.Prime := ⟨p.2⟩
    exact by_contra fun hn => not_lt_of_ge (hp _ hn t) hl

end Input
end ConnectedDS
