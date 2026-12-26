module

public import ConnectedDS.Height
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Polynomial Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Patterns
variable {I : Type} [Fintype I] (p : I → ℤ[X])

@[expose] def Occurs (s : Finset I) : Prop :=
  ∃ (F : Type) (_ : Field F) (φ : ℤ[X] →+* F), ∀ i, i ∈ s ↔ φ (p i) ≠ 0

@[expose] def all : Finset (Finset I) := univ.filter (Occurs p)
@[expose] def test (s : Finset I) := ∏ i ∈ s, p i

omit [Fintype I] in
theorem detects {s : Finset I} (hs : Occurs p s) :
    ∃ (F : Type) (_ : Field F) (φ : ℤ[X] →+* F), φ (test p s) ≠ 0 ∧
      ∀ t : Finset I, s.card ≤ t.card → t ≠ s → φ (test p t) = 0 := by
  obtain ⟨F,hF,φ,h⟩ := hs
  let _ := hF
  refine ⟨F,hF,φ,?_,fun t ht hn => ?_⟩
  · rw [test,map_prod]
    exact prod_ne_zero_iff.mpr fun i hi => (h i).mp hi
  · by_contra he
    rw [test,map_prod] at he
    apply hn
    exact eq_of_subset_of_card_le (fun i hi => (h i).mpr (prod_ne_zero_iff.mp he i hi)) ht

omit [Fintype I] in
theorem disjoint_sums {S T : Finset (Finset I)} (hd : Disjoint S T)
    (hs : ∀ s ∈ S ∪ T, Occurs p s) (he : ∑ s ∈ S, test p s = ∑ t ∈ T, test p t) :
    S ∪ T = ∅ := by
  by_contra hn
  obtain ⟨s,h,hmin⟩ := exists_min_image (S ∪ T) Finset.card (ne_empty_iff_nonempty.mp hn)
  obtain ⟨F,hF,φ,hp,hz⟩ := detects p (hs s h)
  let _ := hF
  have hh (A : Finset (Finset I)) (ha : A ⊆ S ∪ T) :
      φ (∑ t ∈ A, test p t) = if s ∈ A then φ (test p s) else 0 := by
    rw [map_sum]
    split <;> rename_i h'
    · exact sum_eq_single_of_mem s h' (fun t ht => hz t (hmin t (ha ht)))
    · exact sum_eq_zero (fun t ht => hz t (hmin t (ha ht)) (by rintro rfl; contradiction))
  have h' := congrArg φ he
  rw [hh S subset_union_left,hh T subset_union_right] at h'
  rcases mem_union.mp h with h | h
  · rw [ite_eq_left h,ite_eq_right (disjoint_left.mp hd h)] at h'
    exact hp h'
  · rw [ite_eq_left h,ite_eq_right (disjoint_right.mp hd h)] at h'
    exact hp h'.symm

/-- Different collections of realized patterns have different polynomial
sums. A smallest pattern in the symmetric difference separates the sums. -/
theorem distinguish {S T : Finset (Finset I)} (hs : S ⊆ all p) (ht : T ⊆ all p)
    (he : ∑ s ∈ S, test p s = ∑ t ∈ T, test p t) : S = T := by
  have hh : ∑ s ∈ S \ T, test p s = ∑ t ∈ T \ S, test p t := by
    rw [← sdiff_inter_self_left S T,← sdiff_inter_self_left T S]
    rw [sum_sdiff_eq_sub (inter_subset_left),sum_sdiff_eq_sub (inter_subset_left),he,inter_comm]
  have hu := disjoint_sums p (S := S \ T) (T := T \ S) (by simp [disjoint_left];tauto)
    (by
      intro s h
      apply (mem_filter.mp (show s ∈ all p from ?_)).2
      rcases mem_union.mp h with h|h
      · exact hs (mem_sdiff.mp h).1
      · exact ht (mem_sdiff.mp h).1) hh
  ext s
  have h : s ∉ (S \ T) ∪ (T \ S) := by simp [hu]
  simp only [mem_union,mem_sdiff] at h
  tauto

end Patterns
end ConnectedDS
