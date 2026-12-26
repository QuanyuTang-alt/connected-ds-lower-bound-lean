module

public import ConnectedDS.CellBlock
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Cells

theorem Binary.bounds {x : ℝ} (h : Binary x) : 0 ≤ x ∧ x ≤ 1 := by
  rcases h with rfl|rfl <;> norm_num

theorem Binary.sub_abs {x y : ℝ} (h : Binary x) (g : Binary y) (hd : x ≠ y) :
    |x-y| = 1 := by
  rcases h with rfl|rfl <;> rcases g with rfl|rfl <;> norm_num at *

@[expose] def Opp (p n : Label) := spin p = 1 ∧ spin n = -1

@[expose] def PairBinary (v : Label → ℝ) :=
  ∀ p n, Opp p n → Binary (v p + v n)

theorem nonneg_shift (v : Label → ℝ) (h : PairBinary v) :
    ∃ a : ℝ, ∃ u : Label, spin u = 1 ∧ v u = a ∧ ∀ p, 0 ≤ v p - a*spin p := by
  let S := univ.filter (fun p => spin p = 1)
  have hs : S.Nonempty := ⟨lead,mem_filter.mpr ⟨mem_univ _,spin_lead⟩⟩
  obtain ⟨u,hu,hm⟩ := exists_min_image S v hs
  have he := (mem_filter.mp hu).2
  refine ⟨v u,u,he,rfl,fun p => ?_⟩
  rcases spin_cases p with hp|hp
  · rw [hp,mul_one]
    exact sub_nonneg.mpr (hm p (mem_filter.mpr ⟨mem_univ _,hp⟩))
  · rw [hp]
    linarith [(h u p ⟨he,hp⟩).bounds.1]

@[expose] def delta {I : Type} (i j : I) : ℝ := if i = j then 1 else 0

theorem delta_symm {I : Type} (i j : I) : delta i j = delta j i := by
  simp only [delta,eq_comm]

theorem delta_dot {I : Type} [Fintype I] (i : I) (f : I → ℝ) : delta i ⬝ᵥ f = f i := by
  simp [dotProduct,delta]

theorem delta_binary {I : Type} (i j : I) : Binary (delta i j) := by simp [Binary,delta]; exact or_iff_not_imp_left.mpr not_not.mp

theorem pin (v : Label → ℝ) (h : PairBinary v) (ht : Binary (∑ p, v p)) :
    ∃ x : Label, ∀ f : Label → ℝ, spin ⬝ᵥ f = 0 →
      v ⬝ᵥ f = (∑ p, v p) * f x := by
  obtain ⟨a,u,hu,he,hn⟩ := nonneg_shift v h
  let w : Label → ℝ := fun p => v p - a*spin p
  have hs : ∑ p, w p = ∑ p, v p := by simp [w,sum_sub_distrib,← mul_sum,spin_sum]
  have hp : PairBinary w := by
    intro p n ho
    convert h p n ho using 1
    simp [w,ho.1,ho.2]
  have hz : w u = 0 := by simp [w,hu,he]
  have hd : ∀ f, spin ⬝ᵥ f = 0 → v ⬝ᵥ f = w ⬝ᵥ f := by
    intro f hf
    change _ = (v - a • spin) ⬝ᵥ f
    rw [sub_dotProduct,smul_dotProduct,hf,smul_zero,sub_zero]
  by_cases hx : ∃ x, w x = 1
  · obtain ⟨x,hx⟩ := hx
    have hall : ∀ p, p ≠ x → w p = 0 := by
      intro p hne
      have hh := sum_le_sum_of_subset_of_nonneg (s := {p,x}) (subset_univ _)
        (f := w) (fun p _ _ => hn p)
      rw [sum_pair hne,hx,hs] at hh
      exact le_antisymm (by linarith [ht.bounds.2]) (hn p)
    refine ⟨x,fun f hf => ?_⟩
    rw [hd _ hf,← hs,dotProduct,sum_eq_single x,sum_eq_single x,hx]
    all_goals first | intro y _ hy; simp only [hall y hy,zero_mul] | simp
  · have hz' : ∀ n, spin n = -1 → w n = 0 := by
      intro n hn'
      have hc := hp u n ⟨hu,hn'⟩
      rw [hz,zero_add] at hc
      exact hc.resolve_right (fun hh => hx ⟨n,hh⟩)
    obtain ⟨n,hn'⟩ := opposite u
    rw [hu] at hn'
    have zw : w = 0 := by
      funext p
      rcases spin_cases p with e|e
      · have hc := hp p n ⟨e,hn'⟩
        rw [hz' n hn',add_zero] at hc
        exact hc.resolve_right (fun hh => hx ⟨p,hh⟩)
      · exact hz' p e
    exact ⟨u,fun f hf => by rw [hd _ hf,← hs,zw]; simp⟩

end Cells
end ConnectedDS
