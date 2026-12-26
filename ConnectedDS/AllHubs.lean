module

public import ConnectedDS.LocateEdge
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

theorem inhabited {f : Site B R → ℝ} (h : M.Observed f) (i : Site B R) (hi : f i = 1) :
    ∃ w, M.probe f w = 1 := by
  by_contra! hn
  have hz : M.probe f = 0 := funext (fun w => (M.probe_binary h w).resolve_right (hn w))
  have ht : M.val.apply (right X f) ⬝ᵥ M.val.apply (right X f) = 0 :=
    dotProduct_self_eq_zero.mpr hz
  rw [M.val.dot,dotProduct_self_eq_zero] at ht
  have he := congrFun ht (.inr i)
  simp [hi] at he

theorem starting : ∃ w, M.Located w ⟨0,by have := T.many;omega⟩ (.inl hub) := by
  let j : Fin B := ⟨0,by have := T.many;omega⟩
  obtain ⟨w,hw⟩ := M.inhabited (M.part (some false) (.inl hub)) (j,.inl hub)
    (by simp [zone,role,kind,delta,j,region,endAt])
  obtain ⟨k,hk,he⟩ := M.zone_end hw
  have hk' : k = j := end_inj hk (by simp [j,endAt])
  exact ⟨w,M.locate_solo (M.zone_sub hw) (he.trans (congrArg (fun q : Fin B => (q.val:ℝ)) hk'))⟩

theorem to_gate {j : Fin B} {w : W} (h : M.Located w j (.inl hub)) :
    ∃ v, M.Located v j (.inl gate) :=
  M.solo_reach h gate j (by norm_num [road,link,gate,hub,delta,together,ind])

theorem to_link {j : Fin B} {w : W} (h : M.Located w j (.inl hub)) :
    ∃ v, M.Located v j (.inl link) := by
  obtain ⟨v,hv⟩ := M.to_gate h
  exact M.solo_reach hv link j (by norm_num [road,link,gate,hub,delta,together,ind])

theorem all_hubs (j : Fin B) : ∃ w, M.Located w j (.inl hub) := by
  rcases j with ⟨n,hn⟩
  induction n with
  | zero => exact M.starting
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih (by omega)
    obtain ⟨v,hv⟩ := M.to_link hw
    exact M.solo_reach hv hub _ (by simp [road,hub,link])

theorem all_solos (j : Fin B) (z : Solo) : ∃ w, M.Located w j (.inl z) := by
  obtain ⟨w,hw⟩ := M.all_hubs j
  rcases z with t | ⟨i,b⟩
  · fin_cases t
    · exact ⟨w,hw⟩
    · exact M.to_gate hw
    · exact M.to_link hw
  · exact M.solo_reach hw _ j (by simp [road,hub,link,delta,together])

end Comparison

end Cells
end ConnectedDS
