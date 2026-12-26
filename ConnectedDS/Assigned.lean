module

public import ConnectedDS.NarrowSizes
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Real
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Reader

set_option linter.unusedSectionVars false

variable {V J I : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  [Fintype I] [DecidableEq I]

variable {M : Matrix V V ℝ}

variable {U H : Type} [Fintype U] [DecidableEq U] [Fintype H] [DecidableEq H]
    {s : H → ℕ} {B : Matrix U U ℝ} {A : Matrix U H ℝ}

variable {P ρ n : ℝ} {o : I} {w : H → I} {p : H → ℕ} {D : Frame (plug s B A) I}

@[expose] def direct (f : H → U) : Matrix U H ℝ := of fun u i => if u = f i then 1 else 0
@[expose] def join (s : H → ℕ) (B : Matrix U U ℝ) (f : H → U) := plug s B (direct f)

theorem direct_bit (f : H → U) (u : U) (i : H) : direct f u i = 0 ∨ direct f u i = 1 := by
  by_cases h : u = f i <;> simp [direct,h]

theorem direct_load (f : H → U) (i : H) : load (direct f) i = 1 := by
  have hh : links (direct f) i = {f i} := by ext; simp [links,direct]
  simp [load,hh]

theorem direct_dot (f : H → U) (x : U → ℝ) (i : H) : (direct f)ᵀ i ⬝ᵥ x = x (f i) := by
  simp [direct,dotProduct,ite_mul]

theorem plug_binary (a : Binary B) (hb : ∀ u i, A u i = 0 ∨ A u i = 1) :
    Binary (plug s B A) := by
  constructor
  · rintro (u|v)
    · exact a.diag _
    exact Matrix.one_apply_eq _
  · rintro (u|v) (w|z)
    · exact a.symm _ _
    · rfl
    · rfl
    simp [plug,Matrix.one_apply,eq_comm]
  · rintro (u|v) (w|z)
    · exact a.bit _ _
    · exact hb _ _
    · exact hb _ _
    change (1 : Matrix H H ℝ) v.1 z.1 = 0 ∨ (1 : Matrix H H ℝ) v.1 z.1 = 1
    rw [Matrix.one_apply];split <;> simp

@[expose] def align (U : Type) (s : H → ℕ) (e : H ≃ H) : Space U (s ∘ e) ≃ Space U s :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaCongr e fun i => Equiv.refl (Fin (s (e i))))

theorem align_eq (s : H → ℕ) (e : H ≃ H) {f : H → U} (he : A = direct f) :
    (plug s B A).submatrix (align U s e) (align U s e) = join (s ∘ e) B (f ∘ e) := by
  subst A
  ext (u|⟨i,j⟩) (v|⟨k,l⟩)
  · rfl
  · rfl
  · rfl
  change (1 : Matrix H H ℝ) (e i) (e k) = (1 : Matrix H H ℝ) i k
  simp [Matrix.one_apply]

end Reader
end ConnectedDS
