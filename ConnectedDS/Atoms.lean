module

public import ConnectedDS.Chance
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
variable {I G : Type} [Fintype I] [AddCommGroup G]

@[expose] def partialSum (v : I → G) (s : Finset I) (x : I → Bool) :=
  ∑ i ∈ s, if x i then v i else 0

@[expose] def atom (v : I → G) (s : Finset I) (a : G) :=
  prob fun x => partialSum v s x = a

@[expose] def flip (i : I) : Equiv.Perm (I → Bool) where
  toFun x j := if j = i then !(x j) else x j
  invFun x j := if j = i then !(x j) else x j
  left_inv x := by funext j;by_cases h : j = i <;> simp [h]
  right_inv x := by funext j;by_cases h : j = i <;> simp [h]

variable (v : I → G) {s : Finset I} {i : I}

theorem atom_add (hi : i ∉ s) (a : G) :
    atom v (insert i s) a = (atom v s a + atom v s (a-v i))/2 := by
  let f (x : I → Bool) := flag (partialSum v (insert i s) x = a)
  have hh (x : I → Bool) : f x + f (flip i x) =
      flag (partialSum v s x = a) + flag (partialSum v s x = a-v i) := by
    have he : partialSum v s (flip i x) = partialSum v s x := by
      apply sum_congr rfl
      intro j hj
      have hn : j ≠ i := by rintro rfl;contradiction
      simp [flip,hn]
    have ha (y : I → Bool) : partialSum v (insert i s) y =
        (if y i then v i else 0) + partialSum v s y := sum_insert hi
    have hf : flip i x i = !(x i) := by simp [flip]
    simp only [f,ha,he,hf,eq_sub_iff_add_eq]
    cases hx : x i <;> simp [add_comm]
  have ht := congrArg mean (funext hh)
  rw [mean_add,mean_add,mean_equiv (flip i) f] at ht
  change mean f = _ / 2
  unfold atom prob
  linarith

theorem mass_le (s : Finset I) (T : Finset G) : ∑ a ∈ T, atom v s a ≤ 1 := by
  simp only [atom,prob,← mean_sum]
  apply mean_le
  intro x
  by_cases h : partialSum v s x ∈ T
  · rw [sum_eq_single_of_mem (partialSum v s x) h]
    · simp [flag]
    · exact fun a _ ha => by simp [flag,Ne.symm ha]
  · rw [sum_eq_zero]
    · norm_num
    · exact fun a ha => by simp [flag,show partialSum v s x ≠ a from by rintro rfl;contradiction]

theorem atom_mono {T : Finset I} {b : ℝ} (h : s ⊆ T)
    (hb : ∀ a, atom v s a ≤ b) (a : G) : atom v T a ≤ b := by
  rw [← union_eq_right.mpr h]
  clear h
  induction T using Finset.induction_on generalizing a with
  | empty => simpa using hb a
  | @insert i T hi ih =>
    rw [union_insert]
    by_cases h1 : i ∈ s ∪ T
    · rw [insert_eq_of_mem h1]
      exact ih a
    rw [atom_add v h1]
    linarith [ih a,ih (a-v i)]

end Chance
end ConnectedDS
