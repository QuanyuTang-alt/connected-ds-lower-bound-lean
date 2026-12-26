module

public import ConnectedDS.Slot
public import ConnectedDS.CoarseBands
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

structure Precision (p : H → ℕ) (n T P R g ρ η : ℝ) : Prop where
  big : 200 ≤ P
  order : 100 * P ≤ n
  short : T ≤ P/4
  coarse : R ≤ g
  enough : 100*((Fintype.card H:ℝ)+1) ≤ g
  gap : 2*g ≤ P
  far : ∀ i j, i ≠ j → 4*g ≤ |(p i:ℝ)-p j|
  cost : (Fintype.card H:ℝ)*(2/g) ≤ η
  small : η ≤ 1/100
  zero : 10*n/P^2 ≤ 1/100
  target : 10*(η + 10*n/P^2 + 2/P) ≤ ρ
  tiny : ρ ≤ 1/100

structure Samples (p : H → ℕ) (α : H → ℝ) (n T P ρ : ℝ) : Prop where
  mid : ∀ i, Middle n T P (α i)
  fine : ∀ i, |α i - (p i + 1:ℝ)| ≤ ρ

theorem safe_slot (c : Precision p n T P R g ρ η) (h : Middle n T P t)
    (r : Residual B n T) (he : EigenAt (join s B f) t)
    (hs : Slot s l t η) :
    |t-((s l:ℝ)+1)| ≤ ρ ∧
    |weight t (s l) + rest s f l t (f l) - 1| ≤ 4*(10*n/P^2) := by
  obtain ⟨z,hz⟩ := slot_wave (v := id) (f := f) r h he Function.injective_id hs c.zero
  have hw : Weak (rest s f l t) ((r.E.err t).submatrix id id) η (10*n/P^2) :=
    hs.weak _ (fun _ _ => r.rough h _ _) (by have := h.npos;positivity) c.zero
  refine ⟨(hz.near hw (by linarith [c.big,h.low])).trans (le_trans ?_ c.target),
    hz.weight_bound hw h.tpos⟩
  have hh := one_div_le_one_div_of_le (by linarith [h.pos] : 0 < P/2) h.low
  rw [show 1/(P/2) = 2/P by ring] at hh
  linarith

namespace Precision
variable (c : Precision p n T P R g ρ η)
include c

theorem gpos : 0 < g := by linarith [c.enough,Nat.cast_nonneg (α := ℝ) (Fintype.card H)]

theorem slot (h : Middle n T P t) (hp : |t-p l| ≤ g)
    (hs : ∀ j, |(s j:ℝ)-p j| ≤ g) : Slot s l t η := by
  apply slot_of_space c.gpos (by linarith [c.gap,h.low]) _ c.cost c.small
  intro j hj
  have hh := abs_le.mp hp
  have ht := abs_le.mp (hs j)
  apply le_abs.mpr
  rcases le_abs.mp (c.far j l hj) with ha|ha
  · right;linarith [c.gpos]
  left;linarith [c.gpos]

theorem true_slot (h : Middle n T P t) (hp : |t-p l| ≤ g) : Slot p l t η :=
  c.slot h hp (fun j => by simpa using c.gpos.le)

theorem samples {E : Frame (join p B f) I} {u : ℝ} (r : Residual B n T)
    (b : Coarse E o w n P u R) (q : Layout p n P u R) :
    Samples p (E.val ∘ w) n T P ρ := by
  have hm (i : H) : Middle n T P (E.val (w i)) :=
    ⟨by linarith [c.big],c.order,c.short,
      by linarith [(abs_lt.mp (b.close i)).1,c.gap,c.coarse,q.low i],
      by linarith [(abs_lt.mp (b.close i)).2,q.high i]⟩
  exact ⟨hm,fun i => (safe_slot c (hm i) r (E.has (w i))
    (c.true_slot (hm i) ((b.close i).le.trans c.coarse))).1⟩

end Precision

end Reader
end ConnectedDS
