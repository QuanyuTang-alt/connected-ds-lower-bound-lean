module

public import ConnectedDS.OuterEdges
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

@[expose] def difference (i : Axis) (l : D) := M.probe (diffSide i (T.bitval a l))
@[expose] def value (i : Axis) (l : D) (j : Fin B) (b : Bool) :=
  M.difference i l (M.solo j (side i b))

theorem observed_out {f : Site B R → ℝ} (hf : M.Observed f) {w : W} (hw : M.Outside w) :
    M.probe f w = 0 := by
  have hs : Static (1 : Site B R → ℝ) := by
    refine ⟨fun j r => ?_,fun _ _ _ _ => rfl⟩
    simp [dotProduct,spin_sum]
  have hh : M.val.Reads (right X (1 : Site B R → ℝ)) := by
    constructor
    · rintro (x|x) <;> simp [Binary]
    · intro v
      change Binary (M.probe 1 v)
      by_cases hv : v ∈ Set.range M.place
      · obtain ⟨x,rfl⟩ := hv
        exact Or.inr (M.visit hs x)
      · exact Or.inl (M.outside_static (M.uncovered hv) hs)
  apply (M.probe_binary hf w).resolve_right
  intro hn
  exact zero_ne_one ((M.outside_static hw hs).symm.trans
    (hf.1.subset hh (by rintro (x|x) hx <;> simp_all) w hn))

theorem diff_support (i : Axis) (l : D) {w : W} (h : ∀ b, ¬M.Has w (.inl (side i b))) :
    M.difference i l w = 0 := by
  have he : M.probe (chooseSide i (T.bitval a l)) w = 0 := by
    by_cases ho : M.Outside w
    · exact M.observed_out (M.signals i l) ho
    unfold Outside at ho
    push Not at ho
    obtain ⟨t,ht⟩ := ho
    have hh (b) : t ≠ Sum.inl (side i b) := fun e => h b (e ▸ ht)
    refine M.disj (M.whole t) (M.signals i l) ?_ w ht
    rintro ⟨j,z|⟨r,p⟩⟩ hz
    · simp [role,kind,delta] at hz
      have he : t = Sum.inl z := by by_contra h; simp [h] at hz
      subst t
      have ht : side i true ≠ z := fun e => hh true (by rw [e])
      have hf : side i false ≠ z := fun e => hh false (by rw [e])
      simp [chooseSide,box,delta,ht,hf]
    · simp [chooseSide,box]
  have hz := (M.probe_binary (M.whole _) w).resolve_right (h false)
  rw [signal_decomp,map_add,Pi.add_apply,hz,zero_add] at he
  exact he

theorem diff_other (i : Axis) (l : D) {w : W} {t : Kind R} (hw : M.Has w t)
    (h : ∀ b, t ≠ .inl (side i b)) : M.difference i l w = 0 :=
  M.diff_support i l (fun b h' => h b (M.one_kind hw h'))

end Comparison

end Cells
end ConnectedDS
