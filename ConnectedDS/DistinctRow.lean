module

public import ConnectedDS.RowSums
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Real
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Reader

set_option linter.unusedSectionVars false

variable {V J I : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  [Fintype I] [DecidableEq I]

variable {M : Matrix V V ℝ}

variable {U K L : Type} [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K]
    [Fintype L] [DecidableEq L] {p : L × K → ℕ} {α : L × K → ℝ}
    {f f' : L × K → U} {v : K → U} {n P b D g W : ℝ} {o : L}

namespace Separate
variable (q : Separate p α b D n P)
include q

theorem weight_near {r : L} {i j : K} (h : i ≠ j) (hp : p (r,j) ≤ p (r,i)) :
    1/(2*D) ≤ weight (α (r,i)) (p (r,j)) := by
  obtain ⟨h1,h2⟩ := q.near r i j h hp
  have h3 := one_div_le_one_div_of_le h1 h2
  have h4 := one_div_le_one_div_of_le (show 0 < 2*D by linarith [q.width]) (q.cover r i)
  rw [weight]
  linarith [show 1/D = 2*(1/(2*D)) by ring]

theorem local_lt (hv : Function.Injective v) (m : Matches p α (v ∘ Prod.snd) f n P)
    (r : L) (i : K) : localSum p f (α (r,i)) r i < 1/(2*D) := by
  have hh := m (r,i)
  rw [split_sum,split_sum,local_zero _ _ _ _ hv] at hh
  have h1 := q.distant (v ∘ Prod.snd) (v i) r i
  have h2 := q.distant f (f (r,i)) r i
  simp only [Function.comp_apply] at hh h1
  linarith [(abs_le.mp hh).1,(abs_le.mp h1).2,(abs_le.mp h2).1,q.budget]

theorem distinct (hv : Function.Injective v) (m : Matches p α (v ∘ Prod.snd) f n P)
    (r : L) : Function.Injective (fun j => f (r,j)) := by
  intro i j he
  change f (r,i) = f (r,j) at he
  by_contra hn
  let S := univ.filter (fun a => f (r,i) = f (r,a))
  have hi : i ∈ S := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have hj : j ∈ S := mem_filter.mpr ⟨mem_univ _,he⟩
  obtain ⟨k,hk,hmax⟩ := exists_max_image S (fun k => p (r,k)) ⟨i,hi⟩
  have he' : f (r,i) = f (r,k) := (mem_filter.mp hk).2
  obtain ⟨l,hl,hne⟩ : ∃ l ∈ S, k ≠ l := by
    by_cases h : k = i
    · exact ⟨j,hj,by rw [h];exact hn⟩
    exact ⟨i,hi,h⟩
  have hz (a : K) (ha : a ∈ univ.erase k) :
      0 ≤ if f (r,k) = f (r,a) then weight (α (r,k)) (p (r,a)) else 0 := by
    split_ifs with ha'
    · apply le_trans _ (q.weight_near (Ne.symm (mem_erase.mp ha).1)
        (hmax a (mem_filter.mpr ⟨mem_univ _,he'.trans ha'⟩)))
      exact (one_div_pos.mpr (by linarith [q.width])).le
    exact le_rfl
  have ha := single_le_sum hz (mem_erase.mpr ⟨hne.symm,mem_univ l⟩)
  rw [ite_eq_left (he'.symm.trans (mem_filter.mp hl).2)] at ha
  exact (q.local_lt hv m r k).not_ge ((q.weight_near hne (hmax l hl)).trans ha)
end Separate

end Reader
end ConnectedDS
