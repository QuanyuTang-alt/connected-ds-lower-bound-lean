module

public import ConnectedDS.Frames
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

namespace Pads
variable {X I K J W W' : Type}

variable (T : Marked I K)
theorem simple_adj : Simple T.adj where
  binary := adj_binary _
  diag := by intro i;rw [adj_eq];simp
  symm := adj_flip _

variable [DecidableEq I]

theorem simple_levels {A : Matrix I I ℝ} (h : Simple A) : Simple (withPaths A) := by
  constructor
  · rintro ((i|i)|i) ((j|j)|j) <;>
      simp [withPaths,Binary,Matrix.one_apply] <;>
      first | exact h.binary _ _ | by_cases hx : i = j <;> simp [hx]
  · rintro ((i|i)|i) <;> simp [withPaths,h.diag]
  · rintro ((i|i)|i) ((j|j)|j) <;> simp [withPaths,Matrix.one_apply,eq_comm]
    exact h.symm _ _

abbrev grow (T : Marked I K) : Marked (WithPaths I) K :=
  ⟨(simple_levels (simple_adj T)).graph,fun k => (fun i => Sum.inl (Sum.inl i)) '' T.sets k⟩
theorem grow_adj : (grow T).adj = withPaths T.adj := (simple_levels (simple_adj T)).adj

theorem grow_base (i j : I) :
    (grow T).graph.Adj (.inl (.inl i)) (.inl (.inl j)) ↔ T.graph.Adj i j := by
  change T.adj i j = 1 ↔ _
  rw [adj_eq];by_cases h : T.graph.Adj i j <;> simp [h]

theorem grow_tip (i : I) (v : WithPaths I) :
    (grow T).graph.Adj (.inr i) v ↔ v = .inl (.inr i) := by
  change withPaths T.adj (.inr i) v = 1 ↔ _
  rcases v with (j|j)|j <;> simp [withPaths,Matrix.one_apply,eq_comm]

theorem grow_mid (i : I) (v : WithPaths I) :
    (grow T).graph.Adj (.inl (.inr i)) v ↔ v = .inr i ∨ v = .inl (.inl i) := by
  change withPaths T.adj (.inl (.inr i)) v = 1 ↔ _
  rcases v with (j|j)|j <;> simp [withPaths,Matrix.one_apply,eq_comm]

@[expose] def shifted (Z : J → Set I) : J ⊕ Fin 3 → Set (WithPaths I)
  | .inl j => (fun i => Sum.inl (Sum.inl i)) '' Z j
  | .inr t => Set.range (if t = 0 then Sum.inr else
      if t = 1 then fun i => Sum.inl (Sum.inr i) else fun i => Sum.inl (Sum.inl i))

@[expose] def dress (P : Marked X K) (T : Marked I K) (Z : J → Set I) :=
  glue P (grow T) (shifted Z)

@[expose] def reorder (X I : Type) : Space X I ≃ X ⊕ WithPaths I :=
  (Equiv.sumAssoc X I (I ⊕ I)).trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sumAssoc I I I).symm)

end Pads

end Cells
end ConnectedDS
