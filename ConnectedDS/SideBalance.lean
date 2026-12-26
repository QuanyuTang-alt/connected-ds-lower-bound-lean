module

public import ConnectedDS.SideSum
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
variable {B d : ℕ} {R K L D X W : Type}
  {T : Board B R K L D} {a : Fin B → L} {P : Marked X K}
  {Q : Marked W (K ⊕ Code R D d)}
  [Fintype X] [Fintype W] [Fintype R]

namespace Comparison
variable (M : Comparison T a P d Q)

theorem solo_rhs (i : Axis) (l : D) (j : Fin B) (z : Solo) :
    (Q.adj *ᵥ M.difference i l) (M.solo j z) =
      ∑ t, if t = i then 0 else M.difference t l (M.solo j z) := by
  rw [M.diff_rhs]
  apply add_eq_left.mpr
  apply sum_eq_zero
  intro r _
  exact M.off_wave (fun h => by have hh := M.one_kind h (M.loc_solo j z).has;simp [kind] at hh) _ _

theorem balance (i : Axis) (l : D) (j : Fin B) :
    M.value i l j true + M.value i l j false = 0 := by
  have h := M.solo_rhs i l j hub
  rw [M.diff_sum] at h
  have ht (t : Axis) : M.difference t l (M.solo j hub) = 0 :=
    M.diff_other _ _ (M.loc_solo j hub).has (by simp [kind,hub,side])
  simpa [ht,M.on_road,road,hub,link,side,together,delta,ite_mul] using h

theorem same_axis (i t : Axis) (l : D) (j : Fin B) :
    M.value i l j true = M.value t l j true := by
  by_cases h : i = t
  · rw [h]
  have hh := M.solo_rhs i l j (side t true)
  rw [M.diff_sum,sum_eq_single_of_mem (s := univ) (f := fun u =>
    if u = i then 0 else M.difference u l (M.solo j (side t true))) t (mem_univ _)] at hh
  · rw [ite_eq_right (Ne.symm h)] at hh
    change M.value i l j true = M.difference t l (M.solo j (side t true))
    simpa [M.on_road,road,hub,link,side,together,delta,ite_mul,Ne.symm h] using hh
  · intro u _ hu
    rw [M.diff_other u l (M.loc_solo j (side t true)).has
      (by simp [kind,side,Ne.symm hu])]
    simp

theorem cell_rhs (i : Axis) (l : D) (j : Fin B) (r : R) (p : Label) :
    (Q.adj *ᵥ M.difference i l) (M.pos j r p) =
      M.probe (slab r (T.bitval a l) (wave i)) (M.pos j r p) := by
  rw [M.diff_rhs,sum_eq_zero,zero_add]
  · apply sum_eq_single_of_mem r (mem_univ _)
    intro s _ hs
    exact M.off_wave (fun h => by
      have hh := M.one_kind h (M.loc_pos j r p).has;simp [kind,hs] at hh) _ _
  · intro t _
    rw [M.diff_other t l (M.loc_pos j r p).has (by simp [kind])]
    simp

theorem signal_link (i : Axis) (l : D) (j : Fin B) (r : R) (p : Label) :
    M.probe (slab r (T.bitval a l) (wave i)) (M.pos j r p) = M.value 0 l j true * wave i p := by
  rw [← M.cell_rhs,M.diff_sum]
  have he (k : Fin B) (b : Bool) :
      Q.adj (M.pos j r p) (M.solo k (side i b)) = delta k j * half i b p := by
    rw [adj_flip,M.on_join];rfl
  simp only [he,delta,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  rw [← M.same_axis i 0]
  have hh := M.balance i l j
  unfold half wave
  cases bit p i <;> norm_num [ind,tone]; linarith

end Comparison

end Cells
end ConnectedDS
