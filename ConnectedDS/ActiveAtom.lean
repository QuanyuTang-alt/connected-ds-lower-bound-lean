module

public import ConnectedDS.StrongColumns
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

namespace Krylov
open Chance Walks
variable {I J F : Type} [Fintype I] [DecidableEq I] [Fintype J] [Field F]
  {p q Q : ℕ} {W : Matrix I I ℤ} {V : J → I → ℤ} {S : Finset J}
  {t : F} {v : I ⊕ J → F}

theorem low_mono (h : q ≤ Q) : low F q ⊆ low F Q := by
  intro t ht
  obtain ⟨⟨i,j⟩,_,he⟩ := mem_biUnion.mp ht
  exact mem_biUnion.mpr ⟨(i.castLE (Nat.succ_le_succ h),j.castLE (Nat.succ_le_succ h)),
    mem_univ _,he⟩

omit [Fintype J] in
theorem material {s : Finset (I ⊕ J)} {H : AddSubgroup F}
    (hs : s.card ≤ sep Q) (hv : ∀ i ∉ s, v i ∈ H) :
    ∃ T : Finset I, T.card ≤ sep Q ∧ ∀ i ∉ T, v (.inl i) ∈ H := by
  let T := univ.filter fun i : I => Sum.inl i ∈ s
  refine ⟨T,le_trans ?_ hs,fun i hi => hv _ (fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))⟩
  exact card_le_card_of_injOn Sum.inl (fun _ h => (mem_filter.mp h).2) Sum.inl_injective.injOn

omit [Fintype I] [Fintype J] [Field F] in
theorem few_left {s : Finset (I ⊕ J)} {U : Finset F} (hs : s.card ≤ sep Q)
    (hu : U.card ≤ Q) (hv : ∀ i ∉ s, v i ∈ U) :
    Few (v ∘ Sum.inl) (size Q) := by
  refine ⟨U ∪ s.image v,(card_union_le _ _).trans (Nat.add_le_add hu (card_image_le.trans hs)),?_⟩
  intro i
  by_cases hi : Sum.inl i ∈ s
  · exact mem_union_right _ (mem_image_of_mem _ hi)
  · exact mem_union_left _ (hv _ hi)

theorem Strong.atom_prime [Fact p.Prime] [Algebra (ZMod p) F]
    (h : Strong W V S Q) (hq : 0 < q) (hm : q ≤ Q) (ht : p ≤ q → t ∉ low F q)
    (he : t • (v ∘ Sum.inl) = Walks.liftM F W *ᵥ (v ∘ Sum.inl) +
      ∑ j : J, v (.inr j) • liftV F (V j))
    (h0 : (v ∘ Sum.inr : J → F) = 0 → ∀ j ∈ S, liftV F (V j) ⬝ᵥ (v ∘ Sum.inl) = 0)
    (hv : Spread v (sep Q)) (a : F) : atom v univ a ≤ 2/(q:ℝ) := by
  by_contra! ha
  obtain ⟨s,H,U,hs,hu,hh,hi⟩ := inverse_atom hq ha
  have hs' : s.card ≤ sep Q := hs.trans (by unfold sep;gcongr)
  obtain ⟨i,his,hn⟩ := hv s hs'
  have hp := prime_small (p := p) hu hh (hi _ his) hn
  have hx := few_left (v := v) hs' (hu.trans hm) (fun k hk => hh _ (hi _ hk))
  have hf : Free (Walks.liftM (ZMod p) W) (fun j => liftV (ZMod p) (V j))
      (q+1+size Q) (sep Q) := by
    intro P R hP hR
    apply h.free p (hp.trans hm) P R
    · unfold order;omega
    · intro k;unfold order;have := hR k;omega
  have hz := forced_zero (p := p) (z := v ∘ Sum.inr) hf he hx
    (q := q) (d := size Q) (ht hp) hu hh (material hs' hi)
  have he' : t • (v ∘ Sum.inl) = Walks.liftM F W *ᵥ (v ∘ Sum.inl) := by
    rw [he]
    simp [show ∀ j : J, v (.inr j) = 0 from congrFun hz]
  have hl := unforced_zero (h.sees p (hp.trans hm)) he' hx (h0 hz)
  apply hn
  cases i with
  | inl i => exact congrFun hl i
  | inr j => exact congrFun hz j

end Krylov
end ConnectedDS
