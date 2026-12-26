module

public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Polynomial Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

variable {F : Type} [Field F]

/-- A small cover of all monic divisors, including those with repeated factors. -/
theorem monic_divisor_cover (t : F[X]) (ht : t ≠ 0) :
    ∃ A : Finset F[X], A.card ≤ 2^t.natDegree ∧
      ∀ f : F[X], f.Monic → f ∣ t → f ∈ A := by
  by_cases hu : IsUnit t
  · refine ⟨{1}, by simp; exact Nat.one_le_pow _ _ (by decide), ?_⟩
    exact fun f hf hd => mem_singleton.mpr (hf.eq_one_of_isUnit (isUnit_of_dvd_unit hd hu))
  obtain ⟨p,hm,hi,u,he⟩ := Polynomial.exists_monic_irreducible_factor t hu
  have hn : u ≠ 0 := fun h => ht (by rw [he,h,mul_zero])
  have hd : t.natDegree = p.natDegree + u.natDegree := by
    rw [he, natDegree_mul hi.ne_zero hn]
  have hl : u.natDegree < t.natDegree := by have := hi.natDegree_pos; omega
  obtain ⟨A,ha,hs⟩ := monic_divisor_cover u hn
  refine ⟨A ∪ A.image (p * ·), ?_, ?_⟩
  · calc
      _ ≤ A.card + A.card :=
        (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
      _ ≤ 2 ^ u.natDegree + 2 ^ u.natDegree := Nat.add_le_add ha ha
      _ = 2 ^ (u.natDegree + 1) := by rw [pow_succ, mul_two]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hl
  · intro f hf h
    obtain ⟨v,hv⟩ := h
    have hp : p ∣ f * v := ⟨u, hv.symm.trans he⟩
    have eq := he.symm.trans hv
    rcases hi.prime.dvd_or_dvd hp with ⟨g,rfl⟩ | ⟨w,rfl⟩
    · rw [mul_assoc] at eq
      exact mem_union_right _ (mem_image_of_mem _ (hs g (hm.of_mul_monic_left hf)
        ⟨v, mul_left_cancel₀ hi.ne_zero eq⟩))
    · rw [mul_left_comm f] at eq
      exact mem_union_left _ (hs f hf ⟨w, mul_left_cancel₀ hi.ne_zero eq⟩)
termination_by t.natDegree

theorem divisor_pairs_bound {α : Type} [Fintype α] {f g : α → F[X]}
    (hf : ∀ i, (f i).Monic) (hg : ∀ i, (g i).Monic)
    (hinj : Function.Injective (fun i => (f i,g i))) {t : F[X]} (ht : t ≠ 0) :
    (univ.filter (fun i => f i * g i ∣ t)).card ≤ 4^t.natDegree := by
  obtain ⟨A,ha,hs⟩ := monic_divisor_cover t ht
  let S := univ.filter (fun i => f i * g i ∣ t)
  have hh : S.image (fun i => (f i,g i)) ⊆ A ×ˢ A := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hd := (mem_filter.mp hi).2
    exact mem_product.mpr ⟨hs _ (hf i) ((dvd_mul_right _ _).trans hd),
      hs _ (hg i) ((dvd_mul_left _ _).trans hd)⟩
  rw [← card_image_of_injective S hinj]
  refine (card_le_card hh).trans ?_
  rw [card_product]
  exact (Nat.mul_le_mul ha ha).trans_eq (by rw [← mul_pow]; rfl)

end ConnectedDS
