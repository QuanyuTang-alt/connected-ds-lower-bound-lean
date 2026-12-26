module

public import ConnectedDS.CrossJet
public import ConnectedDS.CellRecognition
public import ConnectedDS.FrameUnits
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

variable {X I J : Type}
namespace Pads

theorem grow_disjoint [DecidableEq I] {T : Marked I K} (hd : T.DisjointMarks) :
    (grow T).DisjointMarks := by
  rintro i j x ⟨v,hv,rfl⟩ ⟨w,hw,h⟩
  have he : w = v := Sum.inl.inj (Sum.inl.inj h)
  exact hd _ _ _ hv (he ▸ hw)

end Pads

namespace Board
open Pads
variable (T : Board B R K L D) (a b : Fin B → L)

theorem fixed_contacts : (grow (T.core a)).sets = (grow (T.core b)).sets := rfl

theorem ports : (grow (T.core a)).DisjointMarks := grow_disjoint (T.core_disjoint a)

theorem full_external [Fintype K] [Fintype R] [Fintype X]
    {P P' : Marked X K} {d : ℕ}
    (hm : Input.EqualMoments (T.full a P d) (T.full b P' d) 2) :
    Input.EqualMoments P P' 2 :=
  exterior_moments (Z := shifted (T.aux a d)) (Z' := shifted (T.aux b d))
    (T.ports a) (T.ports b) rfl hm

theorem full_units [Fintype R] [Fintype X] [DecidableEq X] (P : Marked X K) (d : ℕ) :
    Border.Units ((T.full a P d).graph.adjMatrix ℤ) ↔ Border.Units (P.graph.adjMatrix ℤ) :=
  dress_units _ _ _

end Board

theorem gram_marks {V W J : Type} [Fintype V] [Fintype W] [Fintype X] [Fintype I]
    {P : Marked X K} {P' : Marked I K} {T : Marked V K} {T' : Marked W K}
    {Z : J → Set V} {Z' : J → Set W}
    (hm : Input.EqualMoments (glue P T Z) (glue P' T' Z') 2) (i j : J) :
    (fun x => ind (x ∈ Z i)) ⬝ᵥ (fun x => ind (x ∈ Z j)) =
      (fun x => ind (x ∈ Z' i)) ⬝ᵥ (fun x => ind (x ∈ Z' j)) := by
  have hh := jet_gram hm (false,.inr i) (false,.inr j)
  simpa only [jet,glue_col_r,dotProduct,Fintype.sum_sum_type,right_l,right_r,zero_mul,
    sum_const_zero,zero_add] using hh

theorem shifted_ink {J : Type} (Z : J → Set I) (j : J) :
    (fun x => ind (x ∈ Pads.shifted Z (.inl j))) = levelZero (fun x => ind (x ∈ Z j)) := by
  funext x;rcases x with (x|x)|x <;> simp [levelZero,Pads.shifted]

theorem lvl_dot [Fintype I] (f g : I → ℝ) : levelZero f ⬝ᵥ levelZero g = f ⬝ᵥ g := by
  simp [levelZero,dotProduct,Fintype.sum_sum_type]

theorem full_gram [Fintype R] [Fintype X] {T : Board B R K L D}
    {a b : Fin B → L} {P P' : Marked X K} {d : ℕ}
    (hm : Input.EqualMoments (T.full a P d) (T.full b P' d) 2) (i j : Code R D d) :
    T.ink a d i ⬝ᵥ T.ink a d j = T.ink b d i ⬝ᵥ T.ink b d j := by
  unfold Board.full Pads.dress at hm
  have hh := gram_marks hm (.inl i) (.inl j)
  have he (a : Fin B → L) (c : Code R D d) (x : Site B R) :
      ind (x ∈ T.aux a d c) = T.ink a d c x := (T.ink_binary a c x).ind
  simpa only [shifted_ink,lvl_dot,he] using hh

end Cells
end ConnectedDS
