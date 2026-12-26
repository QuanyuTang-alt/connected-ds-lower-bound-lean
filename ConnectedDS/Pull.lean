module

public import ConnectedDS.BoardImage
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

theorem pull_box (t : Solo) (f : Fin B → ℝ) (h : M.Moves (box t f)) :
    Q.adj *ᵥ M.probe (box t f) = M.probe (T.net a *ᵥ box t f) := by
  unfold Moves Mirror.Carries at h
  rw [T.image_box] at h
  exact h.symm

theorem pull_whole (z : Solo) :
    Q.adj *ᵥ M.probe (role (.inl z)) = M.probe (T.net a *ᵥ role (.inl z)) := by
  have h : M.Moves (role (.inl z)) := (M.whole _).2
  rw [role_box] at h ⊢
  exact M.pull_box _ _ h

@[expose] def outsideMark (r : R) : W → ℝ :=
  M.val.apply (left (Site B R) (T.extMark P r))

theorem outside_eq (r : R) : M.outsideMark r =
    match T.contact r with
    | none => 0
    | some (_,k) => Q.cols.col (.inl k) := by
  rw [outsideMark,Board.extMark];cases T.contact r <;> simp only [map_zero,M.exterior]

theorem outside_zero {w : W} {t : Kind R} (hw : M.Has w t) (r : R) :
    M.outsideMark r w = 0 := by
  rw [M.outside_eq];cases T.contact r <;> simp only [Pi.zero_apply,M.empty_ext hw]

theorem pull_flat (r : R) {f : Label → ℝ} (hf : spin ⬝ᵥ f = 0) :
    Q.adj *ᵥ M.probe (flat r f) =
      f lead • M.outsideMark r + M.probe (T.net a *ᵥ flat r f) := by
  have h := M.move_flat r hf
  unfold Moves Mirror.Carries at h
  rw [T.image_flat,map_add,map_smul] at h
  exact h.symm

theorem pull_solo {v : W} {j : Fin B} {z : Node R} (hv : M.Located v j z) (t : Solo) :
    (Q.adj *ᵥ M.probe (role (.inl t))) v = (T.net a *ᵥ role (.inl t)) (j,z) := by
  rw [M.pull_whole,hv.view _ (T.whole_static a t)]

theorem outside_solo {v : W} (hv : M.Outside v) (t : Solo) :
    (Q.adj *ᵥ M.probe (role (.inl t))) v = 0 := by
  rw [M.pull_whole,M.outside_static hv (T.whole_static a t)]

end Comparison

end Cells
end ConnectedDS
