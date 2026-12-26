module

public import ConnectedDS.SideBalance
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

@[expose] def flagForm (j : Fin B) : (L → ℝ) →ₗ[ℝ] ℝ :=
  (M.seeing (M.solo j (side 0 true))).comp ((diffLin 0).comp
    ({ toFun := fun f => f ∘ a, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } : (L → ℝ) →ₗ[ℝ] Fin B → ℝ))

omit [Fintype R] in
theorem diff_one (i : Axis) : diffSide (B := B) (R := R) i 1 =
    role (.inl (side i true)) - role (.inl (side i false)) := by
  rw [role_box,role_box];rfl

theorem form_unit (j : Fin B) : M.flagForm j 1 = 1 := by
  change M.probe (diffSide 0 1) (M.place (j,.inl (side 0 true))) = 1
  rw [diff_one,map_sub,Pi.sub_apply,M.visit (role_static _),M.visit (role_static _)]
  simp [role,side,kind,delta]

theorem value_binary (l : D) (j : Fin B) : Binary (M.value 0 l j true) := by
  have hh := M.probe_binary (M.signals 0 l) (M.place (j,.inl (side 0 true)))
  rw [signal_decomp,map_add,Pi.add_apply,M.visit (role_static _)] at hh
  change Binary (M.probe (diffSide 0 (T.bitval a l)) (M.place (j,.inl (side 0 true))))
  simpa only [show role (.inl (side 0 false)) ((j,.inl (side 0 true)) : Site B R) = 0 by
    simp [role,kind,side,delta],zero_add] using hh

theorem letter_exists (j : Fin B) : ∃ b, ∀ l, M.value 0 l j true = T.flag l b :=
  T.integral (M.flagForm j) (M.form_unit j) (fun l => M.value_binary l j)

@[expose] def guess (j : Fin B) := (M.letter_exists j).choose

theorem value_true (i : Axis) (l : D) (j : Fin B) :
    M.value i l j true = T.bitval M.guess l j :=
  (M.same_axis i 0 l j).trans ((M.letter_exists j).choose_spec l)

theorem signed_value (i : Axis) (l : D) (j : Fin B) (b : Bool) :
    M.value i l j b = tone b * T.bitval M.guess l j := by
  cases b <;> norm_num [tone,M.value_true]
  linarith [M.balance i l j,M.value_true i l j]

theorem read_wave (s : R) (l : D) (i : Axis) (x : Site B R) :
    M.probe (slab s (T.bitval a l) (wave i)) (M.place x) =
      slab s (T.bitval M.guess l) (wave i) x := by
  rcases x with ⟨j,z|⟨r,p⟩⟩
  · exact M.off_wave (fun h => by
      have hh := M.one_kind h (M.loc_solo j z).has;simp [kind] at hh) l i
  · by_cases he : s = r
    · subst s
      change M.probe _ (M.pos j r p) = _
      rw [M.signal_link,M.value_true]
      simp [slab,sheet,delta]
    · rw [M.off_wave (fun h => by
        have hh := M.one_kind h (M.loc_pos j r p).has;simp [kind,he] at hh)]
      simp [slab,sheet,delta,he]

end Comparison

end Cells
end ConnectedDS
