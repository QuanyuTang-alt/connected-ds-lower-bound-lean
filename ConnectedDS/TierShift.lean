module

public import ConnectedDS.MoveInk
public import ConnectedDS.Plug
public import ConnectedDS.TripTurn
import Mathlib.Tactic.FinCases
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
variable {B d : ℕ} {R K L D : Type} {a b : Fin B → L}
  {T : Board B R K L D} {u : Mirror (Fin B) (Fin B)}

variable [Fintype R]

open Pads
set_option linter.unusedSectionVars false

abbrev Extra (R D : Type) (d : ℕ) := Code R D d ⊕ Fin 3

@[expose] def tier (V : Type) (t : Fin 3) : WithPaths V → ℝ :=
  Sum.elim (Sum.elim (if t = 2 then 1 else 0) (if t = 1 then 1 else 0))
    (if t = 0 then 1 else 0)

theorem tier_mem {V J : Type} (Z : J → Set V) (t : Fin 3) :
    (fun x => ind (x ∈ shifted Z (.inr t))) = tier V t := by
  funext x;fin_cases t <;> rcases x with (x|x)|x <;> simp [tier,shifted]

theorem tier_cover {V J : Type} (Z : J → Set V) (v : WithPaths V) :
    ∃ j, v ∈ shifted Z j := by
  rcases v with (v|v)|v
  · exact ⟨.inr 2,v,rfl⟩
  · exact ⟨.inr 1,v,rfl⟩
  · exact ⟨.inr 0,v,rfl⟩

theorem trip_tier {V I : Type} [Fintype I] (E : Matrix V I ℝ) (t : Fin 3)
    (h : E *ᵥ 1 = 1) : trip E *ᵥ tier I t = tier V t := by
  rw [tier,trip_action];fin_cases t <;> simp [tier,h]

theorem tier_spine (t : Fin 3) : (trip (spine B R))ᵀ *ᵥ tier (Site B R) t = 0 := by
  have hh : (spine B R)ᵀ *ᵥ 1 = 0 :=
    spine_zero (by intro j r;simp [dotProduct,spin_sum])
  rw [trip_T,tier,trip_action]
  funext x;fin_cases t <;> rcases x with (x|x)|x <;> simp [hh]

theorem grow_cols {V : Type} [DecidableEq V] (T : Marked V K) :
    (grow T).cols = tripleZero T.cols := by
  ext ((i|i)|i) k
  all_goals
    change (grow T).cols.col k _ = _
    rw [col_eq]
    simp [tripleZero]
  exact (col_eq T k i).symm

namespace Board
variable (T : Board B R K L D) (a : Fin B → L)

abbrev extras (d : ℕ) := refocus (grow (T.core a)) (shifted (T.aux a d))

theorem extra_left (c : Code R D d) :
    (T.extras a d).cols.col (.inl c) = levelZero (T.ink a d c) := by
  have he : (fun x => ind (x ∈ T.aux a d c)) = T.ink a d c :=
    funext fun x => (T.ink_binary a c x).ind
  exact (funext (col_eq _ _)).trans ((shifted_ink (T.aux a d) c).trans (congrArg levelZero he))

theorem extra_right (t : Fin 3) :
    (T.extras a d).cols.col (.inr t) = tier (Site B R) t :=
  (funext (col_eq _ _)).trans (tier_mem (T.aux a d) t)

theorem extra_off : (trip (spine B R))ᵀ * (T.extras a d).cols = 0 := by
  ext x (c|t)
  · change ((trip (spine B R))ᵀ *ᵥ (T.extras a d).cols.col (.inl c)) x = 0
    rw [T.extra_left,trip_T,levelZero,trip_action,spine_zero (T.balanced a d c)]
    rcases x with (x|x)|x <;> simp
  · exact congrFun (by rw [T.extra_right];exact tier_spine _ :
      (trip (spine B R))ᵀ *ᵥ (T.extras a d).cols.col (.inr t) = 0) x
end Board

theorem Aligned.move_extra (h : Aligned T d a b u) :
    trip (T.mover a b u) * (T.extras a d).cols = (T.extras b d).cols := by
  ext x i
  change (trip (T.mover a b u) *ᵥ (T.extras a d).cols.col i) x = (T.extras b d).cols.col i x
  apply congrFun
  cases i with
  | inl c => rw [T.extra_left,T.extra_left,levelZero,levelZero,trip_action,h.move_ink,
      mulVec_zero]
  | inr t => rw [T.extra_right,T.extra_right,trip_tier _ _ h.move_one]

end Cells
end ConnectedDS
