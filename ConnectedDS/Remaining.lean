module

public import ConnectedDS.RemoveCloud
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

variable {t T : ℝ}

structure Short (d : I → ℝ) (o : I) (w : H → I) (P t : ℝ) : Prop where
  low : ∀ k, -t ≤ d k
  high : ∀ k, k ∉ islands w → k ≠ o → d k ≤ t
  med : ∀ k ∈ islands w, d k ≤ 2*P

structure Room (n P t T : ℝ) (h : ℕ) : Prop where
  pos : 1 ≤ P
  few : 100*(h:ℝ)*P ≤ n
  far : 100*P ≤ n
  lower : 0 ≤ t
  pad : t + 4*(h:ℝ) ≤ T
  upper : T ≤ n/4

theorem remaining (a : Binary B) (c : Narrow s A P ρ)
    (d : DenseTop D o n) (h : Short D.val o w P t)
    (r : Room n P t T (Fintype.card H)) (hl : ∀ i, load A i = 1)
    (hy : P * D.leak w ≤ 2 * Fintype.card H) : Nonempty (Residual B n T) := by
  have hn : (Fintype.card U:ℝ) ≤ n := by
    rw [← d.order,space_card,Nat.cast_add]
    exact le_add_of_nonneg_right (by positivity)
  refine residual_exists a d.pos hn r.upper (residual_mass c d hl r.pos r.few r.far)
    (exterior (D.vec o)) (fun x => ?_) (fun x hx => ?_)
  · apply le_trans _ (residual_low h.low x)
    apply neg_le_neg
    exact mul_le_mul_of_nonneg_right
      (by linarith [r.pad,Nat.cast_nonneg (α := ℝ) (Fintype.card H)]) (self_ge x)
  exact (residual_high c.positive c.pos r.lower h.med h.high x hx).trans
    (mul_le_mul_of_nonneg_right (by linarith [r.pad]) (self_ge x))

variable {W : Type} [Fintype W] [DecidableEq W] {N : Matrix W W ℝ}

theorem Binary.pull (a : Binary M) (f : W → V) : Binary (M.submatrix f f) :=
  ⟨fun _ => a.diag _, fun _ _ => a.symm _ _,fun _ _ => a.bit _ _⟩

theorem Switch.dense (S : Switch M N) {E : Frame M I} (a : Binary M) (b : Binary N)
    (h : DenseTop E o n) (hc : Fintype.card W = Fintype.card V) : DenseTop (S.move E) o n := by
  refine ⟨by rw [hc,h.order],h.pos,h.low,h.high,h.small,?_⟩
  rw [b.mass_eq (S.move E)]
  have hm := h.many
  rw [a.mass_eq E] at hm
  exact hm

theorem switch_eq (e : W ≃ V) (h : M.submatrix e e = N) : Nonempty (Switch M N) := by
  subst N
  exact ⟨Switch.byEquiv M e⟩

end Reader
end ConnectedDS
