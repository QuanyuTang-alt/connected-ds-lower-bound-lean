module

public import ConnectedDS.DistinctRow
public import ConnectedDS.OrderedWeights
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

namespace Ordered
variable (q : Ordered p α o g W n P)
    (hr : ∀ r, Function.Injective (fun j => f (r,j)))
include q hr

theorem miss {i : K} (hi : ∀ j, p (o,j) < p (o,i) → ∀ a, f (a,j) = f (o,j))
    {a : L} (ha : a ≠ o) (hn : f (a,i) ≠ f (o,i)) :
    weight (α (o,i)) (p (a,i)) + g/W^2 ≤ packet p f (f (o,i)) (α (o,i)) a := by
  by_cases he : ∃ j, f (o,i) = f (a,j)
  · obtain ⟨j,hj⟩ := he
    have h1 : i ≠ j := by rintro rfl;exact hn hj.symm
    have h2 : p (o,i) ≤ p (o,j) := by
      by_contra! h
      exact h1 (hr o (hj.trans (hi j h a)))
    rw [packet_hit hr hj]
    exact rise (q.later a ha i i).1 (q.order a i j h1 h2) q.pos (q.later a ha i j).2
  have hz : packet p f (f (o,i)) (α (o,i)) a = 0 := by
    apply sum_eq_zero
    intro j _
    have hn : f (o,i) ≠ f (a,j) := fun h => he ⟨j,h⟩
    simp [hn]
  rw [hz]
  exact skipped (q.low i) (q.later a ha i i).1 q.pos q.width (q.later a ha i i).2

theorem anchored (hv : Function.Injective v) (m : Matches p α (v ∘ Prod.snd) f n P) :
    ∀ i a, f (a,i) = f (o,i) := by
  by_contra! hh
  let S := univ.filter (fun i => ∃ a, f (a,i) ≠ f (o,i))
  obtain ⟨i,a,hi⟩ := hh
  obtain ⟨j,hj,hmin⟩ := exists_min_image S (fun k => p (o,k))
    ⟨i,mem_filter.mpr ⟨mem_univ _,a,hi⟩⟩
  obtain ⟨r,hne⟩ := (mem_filter.mp hj).2
  have ho : r ≠ o := by rintro rfl;exact hne rfl
  have he (k : K) (hk : p (o,k) < p (o,j)) (u : L) : f (u,k) = f (o,k) := by
    by_contra hn
    exact hk.not_ge (hmin k (mem_filter.mpr ⟨mem_univ _,u,hn⟩))
  let x := fun u => packet p f (f (o,j)) (α (o,j)) u -
    packet p (v ∘ Prod.snd) (v j) (α (o,j)) u
  have hx (u : L) : x u = packet p f (f (o,j)) (α (o,j)) u -
      weight (α (o,j)) (p (u,j)) := by
    unfold x
    rw [packet_hit (f := v ∘ Prod.snd) (fun _ => hv) (u := v j) (r := u) (i := j) rfl]
  have hz (u : L) (hu : u ∈ univ.erase o) : 0 ≤ x u := by
    rw [hx]
    by_cases hn : f (u,j) = f (o,j)
    · rw [packet_hit hr hn.symm,sub_self]
    linarith [q.miss hr he (mem_erase.mp hu).1 hn,div_nonneg q.pos.le (sq_nonneg W)]
  have hl := single_le_sum hz (mem_erase.mpr ⟨ho,mem_univ r⟩)
  rw [hx] at hl
  unfold x at hl
  rw [sum_sub_distrib] at hl
  have hm := m (o,j)
  rw [split_sum,split_sum,local_zero _ _ _ _ hv,local_zero _ _ _ _ (hr o)] at hm
  simp only [Function.comp_apply] at hl hm
  linarith [(abs_le.mp hm).1,q.miss hr he ho hne,q.budget]

end Ordered

theorem ordered_ports (a : Separate p α b D n P) (q : Ordered p α o g W n P)
    (hv : Function.Injective v) (m : Matches p α (v ∘ Prod.snd) f n P) :
    ∃ w : K → U, Function.Injective w ∧ f = w ∘ Prod.snd := by
  have hh := a.distinct hv m
  refine ⟨fun j => f (o,j),hh o,?_⟩
  funext x
  exact q.anchored hh hv m x.2 x.1

end Reader
end ConnectedDS
