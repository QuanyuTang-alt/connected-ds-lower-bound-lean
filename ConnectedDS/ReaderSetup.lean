module

public import ConnectedDS.Partners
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

structure Setup (p : H → ℕ) (f : H → U) (n τ T P R g ρ η ε δ Z a b : ℝ) : Prop where
  layout : Layout p n P τ R
  room : Room n P τ T (Fintype.card H)
  precision : Precision p n T P R g ρ η
  paired : Paired p f a b
  ceiling : 2*b ≤ P
  margin : 4*(10*n/P^2) + Fintype.card H*(2/b) + 4/P < 1/(2*a)
  limits : Limits n P ε δ ρ Z (Fintype.card H)
  short : τ ≤ ρ*P
  width : ∀ i, (p i:ℝ)+R ≤ P + ε*P/8

namespace Setup
variable (h : Setup p f n τ T P R g ρ η ε δ Z a b) (c : Coarse E o w n P τ R)
include h

theorem residual (q : Base B n τ) : Nonempty (Residual B n T) :=
  q.residual (by linarith [h.room.pad,Nat.cast_nonneg (α := ℝ) (Fintype.card H)]) h.room.upper

theorem sep (i j : H) (hij : i ≠ j) :
    100*((Fintype.card H:ℝ)+1) ≤ |(p i:ℝ)-p j| := by
  linarith [h.precision.far i j hij,h.precision.enough,h.precision.gpos]

include c

theorem bounds : Bounded E o P ε := by
  have hp := h.limits.pos
  have ht : τ ≤ P/100 := by
    linarith [h.short,mul_le_mul_of_nonneg_right h.limits.thin hp.le]
  refine ⟨hp,h.limits.eps,h.limits.eps_le.trans h.limits.tiny,
    by linarith [c.dense.low,c.dense.pos],fun k => ?_,fun k hk => ?_⟩
  · linarith [c.short.low k]
  by_cases he : k ∈ islands w
  · obtain ⟨i,_,rfl⟩ := mem_image.mp he
    linarith [h.width i,(abs_lt.mp (c.close i)).2]
  linarith [c.short.high k he hk,mul_nonneg h.limits.eps hp.le]

theorem bands (r : Residual B n T) : Bands E.val o w p P ρ := by
  have hs := h.precision.samples r c h.layout
  have hc (i : H) : EigenAt (join p B f) ((E.val ∘ w) i) := E.has (w i)
  refine ⟨c.inj,c.omit_top,fun k hk he => ?_,fun k hk => ?_,hs.fine,
    noninteger h.paired h.precision hs h.ceiling h.margin r hc⟩
  · rw [abs_le];constructor <;> linarith [c.short.low k,c.short.high k hk he,h.short]
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hk
    have hw := (abs_le.mp (hs.fine i)).1
    rw [Function.comp_apply] at hw
    linarith [h.layout.low i,h.precision.tiny,mul_nonneg h.limits.growth.le h.limits.pos.le]

end Setup

end Reader
end ConnectedDS
