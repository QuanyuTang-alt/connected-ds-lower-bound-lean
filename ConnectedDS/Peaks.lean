module

public import ConnectedDS.Energy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Chance
variable {I G : Type} [Fintype I] [AddCommGroup G] {v : I → G} {s : Finset I}
  {q : ℕ} {a : G}

theorem plateau (hq : 0 < q) (ha : 2 / (q:ℝ) < atom v s a)
    (h : ∀ i ∉ s, ∀ x, atom v s x - atom v s (x-v i) ≤ 1 / (q:ℝ)^2) :
    ∃ T : Finset G, T.Nonempty ∧ T.card ≤ q ∧
      ∀ i ∉ s, ∀ x ∈ T, x - v i ∈ T := by
  by_contra! hn
  have build (n : ℕ) (hn' : n ≤ q) : ∃ T : Finset G, T.card = n+1 ∧
      ∀ x ∈ T, 2 / (q:ℝ) < atom v s x + n * (1 / (q:ℝ)^2) := by
    induction n with
    | zero => exact ⟨{a},by simp,by simpa using ha⟩
    | succ n ih =>
      obtain ⟨T,hc,ht⟩ := ih (Nat.le_of_succ_le hn')
      obtain ⟨i,hi,x,hx,hx'⟩ := hn T (card_pos.mp (by omega)) (by omega)
      refine ⟨insert (x - v i) T,by rw [card_insert_of_notMem hx',hc],fun y hy => ?_⟩
      rw [Nat.cast_succ,add_mul,one_mul]
      rcases mem_insert.mp hy with rfl|hy
      · linarith only [ht x hx,h i hi x]
      · linarith only [ht _ hy,show (0:ℝ) ≤ 1/(q:ℝ)^2 by positivity]
  obtain ⟨T,hc,ht⟩ := build q le_rfl
  have he : (q:ℝ) * (1/(q:ℝ)^2) = 1/(q:ℝ) := by field_simp
  have hb (x : G) (hx : x ∈ T) : 1/(q:ℝ) ≤ atom v s x := by
    have hh := ht x hx
    rw [he,show 2/(q:ℝ) = 1/q + 1/q by ring] at hh
    linarith
  have hh := (sum_le_sum hb).trans (mass_le v s T)
  rw [sum_const,nsmul_eq_mul,hc,Nat.cast_succ] at hh
  field_simp at hh
  linarith

@[expose] def periods (T : Finset G) : AddSubgroup G where
  carrier := {u | ∀ x, x ∈ T ↔ x - u ∈ T}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy a
    rw [← sub_sub]
    exact (hx a).trans (hy (a-x))
  neg_mem' := by
    intro x hx a
    rw [sub_neg_eq_add]
    simpa using (hx (a+x)).symm

theorem in_periods {T : Finset G} {u : G} (h : ∀ x ∈ T, x-u ∈ T) : u ∈ periods T := by
  have hi : Function.Injective (fun x => x - u) := sub_left_injective
  have he : T.image (fun x => x-u) = T :=
    eq_of_subset_of_card_le (image_subset_iff.mpr h) (card_image_of_injective T hi).ge
  intro x
  refine ⟨h x,fun hx => ?_⟩
  rw [← he] at hx
  obtain ⟨y,hy,he'⟩ := mem_image.mp hx
  exact (hi he') ▸ hy

theorem few_periods {T : Finset G} (h : T.Nonempty) :
    ∃ u : Finset G, u.card ≤ T.card ∧ ∀ x ∈ periods T, x ∈ u := by
  obtain ⟨a,ha⟩ := h
  refine ⟨T.image (fun y => a-y),card_image_le,fun x hx => ?_⟩
  exact mem_image.mpr ⟨a-x,(hx a).mp ha,sub_sub_cancel _ _⟩

/-- A large atom forces a small additive subgroup containing all but
a bounded number of coefficients. The group need not be finite. -/
theorem inverse_atom (hq : 0 < q) (ha : 2 / (q:ℝ) < atom v univ a) :
    ∃ (s : Finset I) (H : AddSubgroup G) (U : Finset G),
      s.card ≤ 4*q^4 ∧ U.card ≤ q ∧ (∀ x ∈ H, x ∈ U) ∧ ∀ i ∉ s, v i ∈ H := by
  obtain ⟨s,hs,hh⟩ := smooth v (ε := 1/(q:ℝ)^2) (by positivity)
  obtain ⟨x,hx⟩ : ∃ x, 2/(q:ℝ) < atom v s x := by
    by_contra! hn
    exact ha.not_ge (atom_mono v (subset_univ s) hn a)
  obtain ⟨T,hT,hc,hv⟩ := plateau hq hx hh
  obtain ⟨U,hu,hw⟩ := few_periods hT
  refine ⟨s,periods T,U,?_,hu.trans hc,hw,fun i hi => in_periods (hv i hi)⟩
  field_simp at hs
  rw [mul_comm]
  exact_mod_cast hs

end Chance
end ConnectedDS
