module

public import ConnectedDS.Comparison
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

@[expose] def atoms (X : Type) (B : ℕ) (e : Zone) (r : R) (p : Label) :=
  right X (slice (B := B) e r (delta p))

omit [Fintype X] [Fintype R] in
theorem atoms_mix (e : Zone) (r : R) (f : Label → ℝ) :
    right X (slice e r f) = mix (atoms X B e r) f := by
  rw [slice_mix]
  simp only [mix,map_sum,map_smul,atoms]

theorem atom_pairs (e : Zone) (r : R) {p n} (h : Opp p n) :
    M.val.Reads (atoms X B e r p + atoms X B e r n) ∧
    M.val.Carries (T.model a P d).adj Q.adj (atoms X B e r p + atoms X B e r n) := by
  have hh := M.pairs e r h
  rw [Observed,atoms_mix,mix_pair] at hh
  exact hh

theorem pin_slice (e : Zone) (r : R) (w : W) :
    ∃ p : Label, ∀ f : Label → ℝ, spin ⬝ᵥ f = 0 →
      M.probe (slice e r f) w = M.probe (zone e (.inr r)) w * f p := by
  have ht := (M.part e (.inr r)).1.2 w
  rw [zone_slice,atoms_mix] at ht
  simp only [probe,LinearMap.comp_apply,zone_slice,atoms_mix]
  exact mix_pin _ _ (fun _ _ h => (M.atom_pairs e r h).1.2 w) ht

@[expose] def Moves (f : Site B R → ℝ) :=
  M.val.Carries (T.model a P d).adj Q.adj (right X f)

theorem move_slice (e : Zone) (r : R) {f : Label → ℝ} (h : spin ⬝ᵥ f = 0) :
    M.Moves (slice e r f) := by
  rw [Moves,atoms_mix]
  exact mix_carry _ (fun _ _ hh => (M.atom_pairs _ _ hh).2) f h

theorem move_flat (r : R) {f : Label → ℝ} (h : spin ⬝ᵥ f = 0) :
    M.Moves (flat r f) := by
  rw [Moves,flat_decomp,map_sum]
  exact Mirror.Carries.sum (fun e => M.move_slice e r h)

theorem move_static {f : Site B R → ℝ} (h : Static f) : M.Moves f := by
  obtain ⟨g,hg,he⟩ := static_decomp h
  rw [Moves,he,map_sum]
  apply Mirror.Carries.sum
  intro e
  rw [map_add,map_sum,map_sum]
  apply Mirror.Carries.add
  · apply Mirror.Carries.sum
    intro z
    rw [map_smul]; exact Mirror.Carries.smul _ (M.part _ _).2
  · exact Mirror.Carries.sum (fun r => M.move_slice e r (hg e r))

theorem sub {f g : Site B R → ℝ} (hf : M.Observed f) (hg : M.Observed g)
    (h : ∀ i, f i = 1 → g i = 1) (w : W) (hw : M.probe f w = 1) : M.probe g w = 1 :=
  hf.1.subset hg.1 (by rintro (x|i) h'; · simp at h'
                       exact h i h') w hw

theorem disj {f g : Site B R → ℝ} (hf : M.Observed f) (hg : M.Observed g)
    (h : ∀ i, f i = 1 → g i = 0) (w : W) (hw : M.probe f w = 1) : M.probe g w = 0 :=
  hf.1.exclusive hg.1 (by rintro (x|i) h'; · simp at h'
                          exact h i h') w hw

theorem witness {f : Site B R → ℝ} (hf : M.Observed f)
    (w : W) (hw : M.probe f w = 1) : ∃ i, f i = 1 := by
  obtain ⟨x|i,h,_⟩ := hf.1.hit hf.1 w hw hw
  · simp at h
  · exact ⟨i,h⟩

end Comparison

end Cells
end ConnectedDS
