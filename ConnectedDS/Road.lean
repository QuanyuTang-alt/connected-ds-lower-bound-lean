module

public import ConnectedDS.CellSolo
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
variable {B : ℕ} {R K L D : Type}

theorem succ_sum (j : Fin B) : (∑ k : Fin B, ind (j.val + 1 = k.val)) =
    1 - ind (endAt true j) := by
  by_cases hj : j.val + 1 < B
  · let k : Fin B := ⟨j.val+1,hj⟩
    have hh : ¬endAt true j := by simp [endAt,hj.ne]
    rw [sum_eq_single_of_mem k (mem_univ _),ind_false hh]
    · simp [k]
    · intro x _ h;exact ind_false (fun he => h (Fin.ext he.symm))
  · have hh : endAt true j := by simp [endAt];omega
    rw [ind_true hh,sub_self]
    exact sum_eq_zero (fun k _ => ind_false (by omega))

theorem pred_sum (j : Fin B) : (∑ k : Fin B, ind (k.val + 1 = j.val)) =
    1 - ind (endAt false j) := by
  by_cases hj : j.val ≠ 0
  · let k : Fin B := ⟨j.val-1,by omega⟩
    have hh : ¬endAt false j := by simp [endAt,hj]
    rw [sum_eq_single_of_mem k (mem_univ _),ind_false hh]
    · rw [ind_true (show k.val+1=j.val by simp [k];omega),sub_zero]
    · intro x _ h;exact ind_false (fun he => h (Fin.ext (by simp [k];omega)))
  · have hh : endAt false j := by simpa [endAt] using hj
    rw [ind_true hh,sub_self]
    exact sum_eq_zero (fun k _ => ind_false (by omega))

theorem road_sum (z t : Solo) (j : Fin B) :
    (∑ k, road z t j k) = if z = link ∧ t = hub then 1 - ind (endAt true j)
      else if z = hub ∧ t = link then 1 - ind (endAt false j) else ind (together z t) := by
  unfold road
  split_ifs
  · exact succ_sum j
  · exact pred_sum j
  · simp [delta]

theorem road_steady (z t : Solo) : UniformEnds (B := B) (fun j => ∑ k, road z t j k) := by
  intro j k h
  simp only [road_sum,h]

theorem edge_unique {z : Fin B → Fin B → ℝ} (h : EdgeStep z)
    {j k l : Fin B} (hk : z j k ≠ 0) (hl : z j l ≠ 0) : k = l := by
  obtain ⟨a,b,h⟩ := h
  exact Fin.ext (Nat.add_right_cancel ((h j k hk).symm.trans (h j l hl)))

theorem joiner_sum (z : Solo) : (∑ p, joiner z p) = if z = hub then 16 else
    if z = gate ∨ z = link then 0 else 8 := by
  rcases z with i|⟨i,b⟩
  · fin_cases i <;> norm_num [joiner,delta,hub,gate,link,label_count]
  · simp [joiner,half_sum,hub,gate,link]

end Cells
end ConnectedDS
