module

public import ConnectedDS.CliqueBound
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

variable {t R : ℝ} {f : H → U}

structure Coarse (E : Frame (join p B f) I) (o : I) (w : H → I) (n P t R : ℝ) : Prop where
  dense : DenseTop E o n
  short : Short E.val o w P t
  inj : Function.Injective w
  omit_top : o ∉ islands w
  close : ∀ i, |E.val (w i) - p i| < R

theorem join_many (c : Base B n t) (p : H → ℕ) (f : H → U) :
    499*n^2/1000 < massOf (join p B f) := by
  rw [join,plug_mass _ _ _ (direct_bit f) (direct_load f)]
  apply lt_add_of_lt_of_nonneg _ (sum_nonneg fun i _ => by positivity)
  linarith [c.density,sq_pos_of_pos c.pos]

theorem coarse_exists (c : Base B n t) (l : Layout p n P t R)
    (hc : (Fintype.card (Space U p):ℝ) = n) (E : Frame (join p B f) I) :
    ∃ o w, Coarse E o w n P t R := by
  have hm := join_many c p f
  have he : 499*n/1000 * ((1:Space U p → ℝ) ⬝ᵥ 1) < massOf (join p B f) := by
    rw [total_ones,hc];linarith
  obtain ⟨o,ho⟩ := E.peak 1 he
  choose w hw using c.near_size l E
  have hl (i : H) : t < E.val (w i) := by linarith [(abs_lt.mp (hw i)).1,l.gap,l.low i]
  have hu (i : H) : E.val (w i) ≤ 2*P := by linarith [(abs_lt.mp (hw i)).2,l.high i]
  have hi : Function.Injective w := by
    intro i j h
    by_contra hn
    have h1 := abs_lt.mp (hw i)
    rw [h] at h1
    rcases le_abs.mp (l.far i j hn) with h'|h' <;> linarith [(abs_lt.mp (hw j)).1,(abs_lt.mp (hw j)).2]
  have hnot : o ∉ islands w := by
    intro h
    obtain ⟨i,_,h'⟩ := mem_image.mp h
    have hy := hu i
    rw [h'] at hy
    linarith [c.pos,l.small]
  have hcap : insert o (islands w) = univ.filter (fun i => t < E.val i) := by
    apply eq_of_subset_of_card_le
    · intro i h
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rcases mem_insert.mp h with rfl|hi'
      · linarith [c.tiny,c.pos]
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi'
      exact hl j
    rw [card_insert_of_notMem hnot,islands,card_image_of_injective _ hi,card_univ]
    exact c.cap_count E
  have hv (k : I) (hk : k ∉ islands w) (hko : k ≠ o) : E.val k ≤ t := by
    by_contra! hx
    have hh : k ∈ insert o (islands w) := hcap.symm ▸ (mem_filter.mpr ⟨mem_univ k,hx⟩ :
      k ∈ univ.filter (fun i => t < E.val i))
    exact hk ((mem_insert.mp hh).resolve_left hko)
  have hf (k : I) (hk : k ∈ islands w) : E.val k ≤ 2*P := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hk
    exact hu i
  refine ⟨o,w,⟨hc,c.pos,ho.le,(c.join_range l E o).2,?_,hm.le⟩,
    ⟨fun k => (c.join_range l E k).1,hv,hf⟩,hi,hnot,hw⟩
  intro k hk
  by_cases h : k ∈ islands w
  · linarith [l.small,c.pos,hf k h]
  linarith [c.tiny,c.pos,hv k h hk]

end Reader
end ConnectedDS
