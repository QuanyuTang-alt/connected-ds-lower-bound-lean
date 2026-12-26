module

public import ConnectedDS.TrackLink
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

variable {B d g : ℕ} {I R C K : Type}

namespace Link

theorem sign_ind (p : Prop) : SignValue (ind p) := by
  rcases ind_binary p with he|he <;> simp [he,SignValue]

@[expose] def stationary (z : Fin B → Fin B → ℝ)
    (hf : ∀ j k, SignValue (z j k)) (hs : EdgeStep z)
    (hr : ∀ F : ℝ → ℝ, F 0 = 0 → UniformEnds (fun j => ∑ k, F (z j k)))
    (hc : ∀ F : ℝ → ℝ, F 0 = 0 → UniformEnds (fun j => ∑ k, F (z k j))) :
    Link B I d g where
  mob := false
  fix := z
  val _ := 0
  fx := hf
  va _ := .zero
  step := hs
  rows := hr
  cols := hc
  signs x hx := by simp only [ind_false (Ne.symm hx)];exact named_zero

theorem sum_same (p : Prop) (F : ℝ → ℝ) (hf : F 0 = 0) (j : Fin B) :
    (∑ k, F (ind (j = k ∧ p))) = F (ind p) := by
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · simp
  · intro k _ hk;simp [Ne.symm hk,hf]

@[expose] def same (p : Fin B → Prop) (hp : UniformEnds p) : Link B I d g :=
  stationary (fun j k => ind (j = k ∧ p j)) (fun _ _ => sign_ind _)
    ⟨false,false,fun j k h => by
      by_cases he : j = k
      · rw [he]
      · simp [he] at h⟩
    (fun F hf j k h => by dsimp only;rw [sum_same _ _ hf,sum_same _ _ hf,hp j k h])
    (fun F hf j k h => by
      have hh (j : Fin B) : (∑ k, F (ind (k = j ∧ p k))) = F (ind (p j)) := by
        rw [sum_eq_single_of_mem j (mem_univ _)]
        · simp
        · intro k _ hk;simp [hk,hf]
      dsimp only;rw [hh,hh,hp j k h])

theorem prev_sum (j : Fin B) (F : ℝ → ℝ) (hf : F 0 = 0) :
    (∑ k : Fin B, F (ind (j.val = k.val+1))) = if endAt false j then 0 else F 1 := by
  split
  · rename_i h
    have he : j.val = 0 := h
    simp [he,hf]
  · rename_i h
    have he : j.val ≠ 0 := h
    let i : Fin B := ⟨j.val-1,by omega⟩
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · have hh : j.val = i.val + 1 := by simp only [i];omega
      simp [hh]
    · intro k _ hk
      have : j.val ≠ k.val + 1 := by simp only [i,ne_eq,Fin.ext_iff] at hk;omega
      simp [this,hf]

theorem next_sum (j : Fin B) (F : ℝ → ℝ) (hf : F 0 = 0) :
    (∑ k : Fin B, F (ind (k.val = j.val+1))) = if endAt true j then 0 else F 1 := by
  split
  · rename_i h
    have he : j.val + 1 = B := h
    apply sum_eq_zero
    intro k _
    simp [he,k.isLt.ne,hf]
  · rename_i h
    have he : j.val + 1 ≠ B := h
    let i : Fin B := ⟨j.val+1,by omega⟩
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [i]
    · intro k _ hk
      have : k.val ≠ j.val+1 := by simp only [i,ne_eq,Fin.ext_iff] at hk;omega
      simp [this,hf]

@[expose] def backward : Link B I d g :=
  stationary (fun j k => ind (j.val = k.val+1)) (fun _ _ => sign_ind _)
    ⟨false,true,fun j k h => by
      by_cases he : j.val = k.val + 1
      · exact he
      · simp [he] at h⟩
    (fun F hf j k h => by dsimp only;rw [prev_sum j F hf,prev_sum k F hf,propext (h false)])
    (fun F hf j k h => by dsimp only;rw [next_sum j F hf,next_sum k F hf,propext (h true)])

end Link

end Cells
end ConnectedDS
