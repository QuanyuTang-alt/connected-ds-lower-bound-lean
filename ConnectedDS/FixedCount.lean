module

public import ConnectedDS.Rewire
public import ConnectedDS.Representatives
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Finset Equiv
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Orbit
variable {I : Type} [Fintype I] [DecidableEq I] {n r L w : ℕ}

variable {U : Finset (SimpleGraph I)}

theorem fixed_loss (e : Perm I) (U : Finset (SimpleGraph I)) (he : 3*r ≤ (moved e).card) :
    (U.filter (fun G => Fixed G e)).card * 2^(r*(Fintype.card I-2*r)) ≤
      2^(Fintype.card I).choose 2 := by
  obtain ⟨S,hs,hd⟩ := pairs e he
  let T := (S ∪ S.image e)ᶜ
  have ht : Disjoint S T := disjoint_left.mpr fun _ h hn =>
    (mem_compl.mp hn) (mem_union_left _ h)
  have hc : T.card = Fintype.card I - 2*r := by
    unfold T
    rw [card_compl,card_union_of_disjoint hd,card_image_of_injective _ e.injective,hs,two_mul]
  have ha (i : I) (hi : i ∈ S) : e i ∉ S ∧ e i ∉ T := by
    have hj := mem_image_of_mem e hi
    exact ⟨disjoint_right.mp hd hj,fun hn => (mem_compl.mp hn) (mem_union_right _ hj)⟩
  simpa only [hs,hc] using fixed_card e U ha ht

@[expose] def fixedPairs (U : Finset (SimpleGraph I)) : Finset (SimpleGraph I × Perm I) :=
  (U ×ˢ univ).filter fun z => Fixed z.1 z.2

theorem fixed_count (hi : Fintype.card I ≤ 2^L)
    (hu : 2^(Fintype.card I).choose 2 ≤ U.card * 2^w)
    (hr : L*Fintype.card I+w ≤ r*(Fintype.card I-2*r)) :
    (fixedPairs U).card ≤ U.card * 2^(Fintype.card I + L*(3*r)+1) := by
  let A := univ.filter (fun e : Perm I => (moved e).card < 3*r)
  let D := univ.filter (fun e : Perm I => 3*r ≤ (moved e).card)
  let C (e : Perm I) := (U.filter (fun G => Fixed G e)) ×ˢ ({e} : Finset (Perm I))
  have hf (e) (he : e ∈ D) : (C e).card * 2^(L*Fintype.card I+w) ≤ U.card * 2^w := by
    unfold C
    rw [card_product,card_singleton,mul_one]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hr)).trans
      ((fixed_loss e U (mem_filter.mp he).2).trans hu)
  have hb : (D.biUnion C).card ≤ U.card := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(L*Fintype.card I+w) by positivity)
    apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
    rw [sum_mul]
    apply (sum_le_sum hf).trans
    rw [sum_const,smul_eq_mul]
    rw [pow_add,← mul_assoc,← mul_assoc,mul_comm U.card]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      ((card_le_univ D).trans (perm_bound hi)))
  have hs : fixedPairs U ⊆ (U ×ˢ A) ∪ D.biUnion C := by
    rintro ⟨G,e⟩ h
    obtain ⟨h,hf⟩ := mem_filter.mp h
    have hg := (mem_product.mp h).1
    rcases lt_or_ge (moved e).card (3*r) with he|he
    · exact mem_union_left _ (mem_product.mpr ⟨hg,mem_filter.mpr ⟨mem_univ _,he⟩⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩,
        mem_product.mpr ⟨mem_filter.mpr ⟨hg,hf⟩,mem_singleton_self _⟩⟩)
  apply (card_le_card hs).trans
  apply (card_union_le _ _).trans
  rw [card_product,pow_succ,← mul_assoc,mul_two]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (small_count hi r))
    (hb.trans (Nat.le_mul_of_pos_right _ (by positivity)))

end Orbit
end ConnectedDS
