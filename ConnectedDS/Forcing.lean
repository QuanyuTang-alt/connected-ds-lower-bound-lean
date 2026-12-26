module

public import ConnectedDS.ReaderSetup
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

variable {T R g η t : ℝ} {α : H → ℝ} {f : H → U} {l : H}

variable {a b ε δ Z τ : ℝ} {E : Frame (join p B f) I}

@[expose] def Reads (p : H → ℕ) (f : H → U) (B : Matrix U U ℝ) (α : H → ℝ) :=
  ∀ i, EigenAt (join p B f) (α i)

@[expose] def Matches (p : H → ℕ) (α : H → ℝ) (f g : H → U) (n P : ℝ) :=
  ∀ i, |rest p f i (α i) (f i) - rest p g i (α i) (g i)| ≤ 8*(10*n/P^2)

theorem matches_of_samples {C : Matrix U U ℝ} {f' : H → U}
    (h : Precision p n T P R g ρ η) (s : Samples p α n T P ρ)
    (r : Residual B n T) (r' : Residual C n T)
    (h1 : Reads p f B α) (h2 : Reads p f' C α) : Matches p α f f' n P := by
  intro i
  have hl := abs_le.mp (s.estimates h r h1 i)
  have hr := abs_le.mp (s.estimates h r' h2 i)
  rw [abs_le];constructor <;> linarith

theorem force (h : Setup p f n τ T P R g ρ η ε δ Z a b) (q : Base B n τ)
    (hc : (Fintype.card (Space U p):ℝ) = n)
    {F : Matrix (Space U p) J ℝ} (hf : Support (join p B f) F Z)
    (hr : Fintype.card J = Fintype.card U + Fintype.card H)
    (S : Switch (join p B f) M) (hm : Binary M)
    (hv : Fintype.card V = Fintype.card (Space U p)) :
    ∃ α, Samples p α n T P ρ ∧ Reads p f B α ∧
      ∃ C : Matrix U U ℝ, Nonempty (Residual C n T) ∧
      ∃ f' : H → U, Reads p f' C α ∧ Matches p α f f' n P ∧
        ∃ e : Space U p ≃ V, M.submatrix e e = join p C f' := by
  have ha : Binary (join p B f) := plug_binary q.binary (direct_bit f)
  let D := canonical ha.herm
  obtain ⟨o,w,hw⟩ := coarse_exists q h.layout hc D
  obtain ⟨r⟩ := h.residual q
  have hs := h.precision.samples r hw h.layout
  have hd := S.dense ha hm hw.dense hv
  have hl := S.support hm hf
  have hb : Bounded (S.move D) o P ε := by
    have h0 := h.bounds hw
    exact ⟨h0.pos,h0.eps,h0.small,h0.top,h0.lower,h0.upper⟩
  have hj : Bands (S.move D).val o w p P ρ := h.bands hw r
  obtain ⟨L⟩ := locate hm hl hd hb hj hw.short h.limits h.room h.layout.low h.sep
    (hv.trans (space_card _ _)) hr
  have hx (i : H) : EigenAt M ((D.val ∘ w) i) := (S.move D).has (w i)
  obtain ⟨C,⟨r'⟩,f',e,he⟩ := hs.exact_form h.precision L hx
  have hz : Reads p f B (D.val ∘ w) := fun i => D.has (w i)
  have hz' : Reads p f' C (D.val ∘ w) := fun i => (hx i).pull e he
  exact ⟨_,hs,hz,C,⟨r'⟩,f',hz',matches_of_samples h.precision hs r r' hz hz',e,he⟩

end Reader
end ConnectedDS
