module

public import ConnectedDS.PadGraph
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

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

variable {B d : ℕ} {R K L D X J I : Type} [Fintype R] [Fintype X] [DecidableEq X]

theorem sum_single_bound {Y : Type} [Fintype Y] (f : Y → ℝ) (hb : ∀ i, Binary (f i))
    (hu : ∀ i j, f i ≠ 0 → f j ≠ 0 → i=j) : ∑ i, f i ≤ 1 := by
  by_cases he : ∃ i, f i ≠ 0
  · obtain ⟨i,hi⟩ := he
    rw [sum_eq_single_of_mem i (mem_univ i) (fun j _ hj => by
      by_contra hn;exact hj (hu j i hn hi)),(hb i).resolve_left hi]
  simp [not_exists.mp he |> fun h i => not_not.mp (h i)]

theorem sum_nodes_bound (f : Site B R → ℝ) (hb : ∀ i, Binary (f i))
    (hu : ∀ (z : Node R) (i j : Fin B), f (i,z) ≠ 0 → f (j,z) ≠ 0 → i=j) :
    ∑ i, f i ≤ 11+16*(Fintype.card R:ℝ) := by
  rw [Fintype.sum_prod_type,sum_comm]
  have h := sum_le_sum (s := univ) (fun z _ =>
    sum_single_bound (fun i => f (i,z)) (fun i => hb _) (hu z))
  simpa [Node,Solo,Axis,label_count,mul_comm] using h

namespace Board
variable (T : Board B R K L D) (a : Fin B → L)

theorem wire_step (z w : Node R) : EdgeStep (fun i j => T.wire a i j z w) := by
  rcases z with z|⟨r,p⟩ <;> rcases w with w|⟨s,q⟩
  · exact road_step _ _
  · refine ⟨false,false,fun i j h => ?_⟩
    by_cases he : i = j
    · rw [he]
    simp [wire,delta,he] at h
  · refine ⟨false,false,fun i j h => ?_⟩
    by_cases he : i = j
    · rw [he]
    simp [wire,delta,he] at h
  by_cases hm : T.mobile r s = true
  · refine ⟨false,false,fun i j h => ?_⟩
    by_cases he : i = j
    · rw [he]
    simp [wire,cell,hm,delta,he] at h
  obtain ⟨c,b,hc⟩ := T.step r s
  refine ⟨c,b,fun i j h => hc i j ?_⟩
  intro he
  simp [wire,cell,hm,he,block_absent] at h

theorem net_row (i : Site B R) : ∑ j, T.net a i j ≤ 11+16*(Fintype.card R:ℝ) := by
  apply sum_nodes_bound _ ((T.net_simple a).binary i)
  intro z j k hj hk
  obtain ⟨c,b,hc⟩ := T.wire_step a i.2 z
  exact Fin.ext (Nat.add_right_cancel ((hc i.1 j hj).symm.trans (hc i.1 k hk)))

theorem contacts_row (P : Marked X K) (v : X) :
    ∑ j, ind (∃ i, v ∈ P.sets i ∧ j ∈ T.contacts i) ≤ 11+16*(Fintype.card R:ℝ) := by
  apply sum_nodes_bound _ (fun _ => ind_binary _)
  rintro (z|⟨r,p⟩) j k hj hk
  · simp [ind,contacts] at hj
  have aux {q : Prop} (h : ind q ≠ 0) : q := by by_contra hn; simp [ind,hn] at h
  obtain ⟨i,_,hi⟩ := aux hj
  obtain ⟨u,_,hu⟩ := aux hk
  change T.contact r = some (j,i) ∧ p = lead at hi
  change T.contact r = some (k,u) ∧ p = lead at hu
  have he := hi.1
  have hf := hu.1
  exact (Prod.mk.inj (Option.some.inj (he.symm.trans hf))).1

end Board

end Cells
end ConnectedDS
