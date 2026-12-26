module

public import ConnectedDS.ListHeight
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Ring

public section
open Polynomial Finset
noncomputable section
namespace ConnectedDS
variable {R K : Type} [CommRing R] [DecidableEq K]

/-- Partially evaluated coefficients, repeated on the unused coordinates
of the index. Keeping the type fixed lets us condition on any prefix. -/
@[expose] def partialList (J : Finset K) (a b : K → R) (c : Finset K → R) (I : Finset K) :=
  ∑ S ∈ J.powerset, c ((I \ J) ∪ S) * (∏ i ∈ S, b i) * ∏ i ∈ J \ S, a i

/-- Split a list into the pairs for one coordinate, with the sign
convention f - h g. -/
@[expose] def pairs (i : K) (c : Finset K → R) (I : Finset K) :=
  (c (I.erase i), -c (insert i I))

@[expose] def specialize (a b : R) (p : Finset K → R × R) (I : Finset K) :=
  a * (p I).1 - b * (p I).2

theorem pairs_injective (i : K) : Function.Injective (pairs (R := R) i) := by
  intro c d h
  funext I
  by_cases hi : i ∈ I
  · simpa [pairs, insert_eq_of_mem hi] using congrArg Prod.snd (congrFun h I)
  · simpa [pairs, erase_eq_of_notMem hi] using congrArg Prod.fst (congrFun h I)

@[simp] theorem partialList_empty (a b : K → R) :
    partialList ∅ a b = id := by
  funext c I
  simp [partialList]

theorem partialList_univ [Fintype K] (a b : K → R) (c : Finset K → R) (I : Finset K) :
    partialList univ a b c I = evaluateList c a b := by
  simp [partialList, evaluateList, compl_eq_univ_sdiff]

theorem partialList_congr {J : Finset K} {a b a' b' : K → R}
    (ha : ∀ i ∈ J, a i = a' i) (hb : ∀ i ∈ J, b i = b' i) :
    partialList J a b = partialList J a' b' := by
  funext c I
  apply sum_congr rfl
  intro S hS
  rw [prod_congr (rfl : S = S) (fun i hi => hb i (mem_powerset.mp hS hi)),
    prod_congr (rfl : J \ S = J \ S) (fun i hi => ha i (mem_sdiff.mp hi).1)]

theorem partialList_insert {J : Finset K} {i : K} (hi : i ∉ J) (a b : K → R) :
    partialList (insert i J) a b =
      specialize (a i) (b i) ∘ pairs i ∘ partialList J a b := by
  funext c I
  simp only [Function.comp_apply, specialize, pairs, partialList, mul_neg, sub_neg_eq_add]
  rw [sum_powerset_insert hi, mul_sum, mul_sum]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro S hS
    have h : i ∉ S := fun hx => hi (mem_powerset.mp hS hx)
    have hx : I \ insert i J = I.erase i \ J := by
      ext j
      simp
      tauto
    rw [hx, insert_sdiff_of_notMem _ h, prod_insert (fun h' => hi (mem_sdiff.mp h').1)]
    ring
  · apply sum_congr rfl
    intro S hS
    have h : i ∉ S := fun hx => hi (mem_powerset.mp hS hx)
    have hx : I \ insert i J ∪ insert i S = insert i I \ J ∪ S := by
      ext j
      simp
      grind
    rw [hx, insert_sdiff_insert, sdiff_insert_of_notMem hi, prod_insert h]
    ring

/-- Each substitution increases the degree by at most its own degree.
The factor of two in the size estimate accounts for adding the two terms. -/
theorem partialList_fits {a b : K → ℤ[X]} {c : Finset K → ℤ[X]}
    {d e : ℕ} {h k : ℝ}
    (hc : ∀ I, Fits (c I) d h)
    (ha : ∀ i, Fits (a i) e k) (hb : ∀ i, Fits (b i) e k)
    (J I : Finset K) :
    Fits (partialList J a b c I) (d + J.card * e) (h * (2 * k) ^ J.card) := by
  induction J using Finset.induction_on generalizing I with
  | empty => simpa using hc I
  | @insert i J hi ih =>
    rw [partialList_insert hi, card_insert_of_notMem hi]
    simp only [Function.comp_apply, specialize, pairs, mul_neg, sub_neg_eq_add]
    have ht := ((ha i).mul (ih (I.erase i))).add ((hb i).mul (ih (insert i I)))
    rw [show d + (J.card + 1) * e = e + (d + J.card * e) by ring,
      show h * (2 * k) ^ (J.card + 1) =
        k * (h * (2 * k) ^ J.card) + k * (h * (2 * k) ^ J.card) by rw [pow_succ]; ring]
    exact ht

end ConnectedDS
