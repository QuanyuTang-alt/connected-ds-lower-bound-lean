module

public import ConnectedDS.GraphCard
public import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.GCongr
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

@[expose] def moved (e : Perm I) := univ.filter (fun i => e i ≠ i)

theorem pairs (e : Perm I) (h : 3*r ≤ (moved e).card) :
    ∃ S : Finset I, S.card = r ∧ Disjoint S (S.image e) := by
  induction r with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ r ih =>
    obtain ⟨S,hs,hd⟩ := ih (by omega)
    have hb : (S ∪ S.image e ∪ S.image e.symm).card < (moved e).card := by
      have hh := card_union_le (S ∪ S.image e) (S.image e.symm)
      have ht := card_union_le S (S.image e)
      rw [card_image_of_injective _ e.symm.injective] at hh
      rw [card_image_of_injective _ e.injective] at ht
      omega
    obtain ⟨i,hi,ho⟩ := exists_mem_notMem_of_card_lt_card hb
    have hn := (mem_filter.mp hi).2
    simp only [mem_union,not_or] at ho
    refine ⟨insert i S,(card_insert_of_notMem ho.1.1).trans (by omega),?_⟩
    rw [image_insert,disjoint_insert_left,disjoint_insert_right]
    exact ⟨fun he => (mem_insert.mp he).elim hn.symm ho.1.2,fun he => ho.2
      (mem_image.mpr ⟨e i,he,e.symm_apply_apply i⟩),hd⟩

theorem restricted (S : Finset I) :
    (univ.filter (fun e : Perm I => moved e ⊆ S)).card ≤ (Fintype.card I)^S.card := by
  let f (e : Perm I) (i : S) := e i
  have hi : Set.InjOn f ↑(univ.filter (fun e : Perm I => moved e ⊆ S)) := by
    intro e he g hg hh
    ext i
    by_cases h : i ∈ S
    · exact congrFun hh ⟨i,h⟩
    have hz (a : Perm I) (ha : moved a ⊆ S) : a i = i := by
      by_contra hn
      exact h (ha (mem_filter.mpr ⟨mem_univ _,hn⟩))
    exact (hz _ (mem_filter.mp he).2).trans (hz _ (mem_filter.mp hg).2).symm
  rw [← card_image_iff.mpr hi]
  exact (card_le_univ _).trans_eq (by rw [Fintype.card_fun,Fintype.card_coe])

theorem small_count (h : Fintype.card I ≤ 2^L) (r : ℕ) :
    (univ.filter (fun e : Perm I => (moved e).card < 3*r)).card ≤
      2^(Fintype.card I + L*(3*r)) := by
  let C (S : Finset I) := univ.filter (fun e : Perm I => moved e ⊆ S)
  let T := univ.filter (fun S : Finset I => S.card < 3*r)
  have hs : (univ.filter (fun e : Perm I => (moved e).card < 3*r)) ⊆ T.biUnion C := by
    intro e he
    exact mem_biUnion.mpr ⟨moved e,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩,
      mem_filter.mpr ⟨mem_univ _,Subset.rfl⟩⟩
  apply (card_le_card hs).trans
  apply card_biUnion_le.trans
  apply le_trans (sum_le_sum (s := T) (g := fun _ => 2^(L*(3*r))) ?_)
  · rw [sum_const,smul_eq_mul,pow_add]
    exact Nat.mul_le_mul_right _ ((card_le_univ T).trans_eq Fintype.card_finset)
  intro S hS
  rw [pow_mul]
  exact (restricted S).trans ((Nat.pow_le_pow_left h _).trans
    (Nat.pow_le_pow_right Nat.one_le_two_pow (mem_filter.mp hS).2.le))

end Orbit
end ConnectedDS
