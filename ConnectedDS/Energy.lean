module

public import ConnectedDS.Atoms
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
  {i : I} {ε : ℝ}

@[expose] def Energy (v : I → G) (s : Finset I) (ε : ℝ) :=
  ∀ T : Finset G, (∑ a ∈ T, (atom v s a)^2) + s.card * ε^2 / 4 ≤ 1

theorem energy_empty (v : I → G) (ε : ℝ) : Energy v ∅ ε := by
  intro T
  simp only [card_empty,Nat.cast_zero,zero_mul,zero_div,add_zero]
  apply le_trans _ (mass_le v ∅ T)
  apply sum_le_sum
  intro a _
  exact pow_le_of_le_one (prob_nonneg _) (prob_le_one _) (by decide)

theorem Energy.add (h : Energy v s ε) (hi : i ∉ s)
    (a : G) (ha : ε < atom v s a - atom v s (a-v i)) (hε : 0 ≤ ε) :
    Energy v (insert i s) ε := by
  intro T
  let U := insert a T
  let f (x : G) := atom v s x
  let g (x : G) := x - v i
  have hs : (∑ x ∈ T, atom v (insert i s) x ^ 2) ≤ ∑ x ∈ U, atom v (insert i s) x ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_insert a T) (fun _ _ _ => sq_nonneg _)
  have hd : ε^2 ≤ ∑ x ∈ U, (f x - f (g x))^2 :=
    le_trans (pow_le_pow_left₀ hε ha.le 2)
      (single_le_sum (f := fun x => (f x - f (g x))^2) (fun _ _ => sq_nonneg _)
        (mem_insert_self a T))
  have hu := h U
  have hv := h (U.image g)
  rw [sum_image (show Set.InjOn g ↑U from fun _ _ _ _ he => sub_left_injective he)] at hv
  have he : 4 * (∑ x ∈ U, atom v (insert i s) x ^ 2) +
      (∑ x ∈ U, (f x - f (g x))^2) =
      2 * (∑ x ∈ U, (f x)^2) + 2 * ∑ x ∈ U, (f (g x))^2 := by
    simp only [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [atom_add v hi]
    unfold f g
    ring
  rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
  unfold f at he hd
  linarith only [hs,hu,hv,hd,he]

theorem smooth (v : I → G) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ s : Finset I, s.card * ε^2 ≤ 4 ∧
      ∀ i ∉ s, ∀ a, atom v s a - atom v s (a-v i) ≤ ε := by
  let S := univ.filter fun s : Finset I => Energy v s ε
  obtain ⟨s,hs,hm⟩ := exists_max_image S Finset.card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,energy_empty v ε⟩⟩
  have hh := (mem_filter.mp hs).2
  refine ⟨s,?_,fun i hi a => ?_⟩
  · have := hh ∅
    rw [sum_empty,zero_add] at this
    linarith
  · by_contra! hn
    have hu := hm (insert i s) (mem_filter.mpr ⟨mem_univ _,hh.add hi a hn hε⟩)
    rw [card_insert_of_notMem hi] at hu
    omega

end Chance
end ConnectedDS
