module

public import ConnectedDS.Dominate
public import ConnectedDS.Degrees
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

variable {F : Matrix V J ℝ} {Z P ε : ℝ} {D : Frame M I} {o : I}

structure Bounded (D : Frame M I) (o : I) (P ε : ℝ) : Prop where
  pos : 0 < P
  eps : 0 ≤ ε
  small : ε ≤ 1/100
  top : 0 < D.val o
  lower : ∀ k, -(P/100) ≤ D.val k
  upper : ∀ k, k ≠ o → D.val k ≤ P + ε * P/8

namespace Bounded
variable (g : Bounded D o P ε) (h : Support M F Z)
include g h

theorem diag_lower (a : Binary M) (i : V) :
    D.val o * D.vec o i ^ 2 ≤ 1 + (P/100)*gram F i i := by
  let f := fun k => -D.val k + if k = o then D.val o else 0
  have hh := h.major_diag D i o f (show 0 ≤ P /100 by linarith [g.pos]) (le_refl (0:ℝ))
    (by
      intro k hk
      have hn : k ≠ o := by rintro rfl;exact g.top.ne' hk
      simp [f,hk,hn])
    (by
      intro k
      by_cases hn : k = o
      · subst k;simp [f];linarith [g.pos]
      simp [f,hn];linarith [g.lower k])
  simp only [f,add_mul,neg_mul,sum_add_distrib,sum_neg_distrib,← D.diag,ite_mul,
    zero_mul,sum_ite_eq',mem_univ,ite_true,a.diag,add_zero] at hh
  linarith

theorem diag_square (a : Binary M) (i : V) :
    deg M i ≤ (2*P)^2*gram F i i + D.val o ^ 2 * D.vec o i ^ 2 := by
  rw [← a.degree,← sq_total,D.square]
  apply h.major_diag D i o (fun k => D.val k ^ 2) (sq_nonneg _) (sq_nonneg _)
  · intro k hk;simp [hk]
  intro k
  split_ifs with hk
  · rw [hk];linarith [sq_nonneg (2*P)]
  have he := mul_le_mul_of_nonneg_right g.small g.pos.le
  rw [add_zero]
  exact sq_le_sq' (by linarith [g.lower k,g.pos]) (by linarith [g.upper k hk,g.pos])

theorem upper_form (x : V → ℝ) :
    x ⬝ᵥ (M *ᵥ x) ≤ (P+ε*P/8)*(x ⬝ᵥ (gram F *ᵥ x)) + D.val o * D.coef x o ^2 := by
  rw [D.quad]
  have hp : 0 ≤ P + ε * P / 8 := by linarith [g.pos,mul_nonneg g.eps g.pos.le]
  apply h.major D x o D.val hp g.top.le (fun _ hk => hk)
  intro k
  split_ifs with hk
  · rw [hk];linarith
  simpa using g.upper k hk

theorem upper_diag (i : V) :
    M i i ≤ (P+ε*P/8)*gram F i i + D.val o * D.vec o i ^2 := by
  simpa [Frame.coef] using g.upper_form h (Pi.single i 1)

theorem upper_pair (a : Binary M) (i j : V) :
    2 + 2*M i j ≤ P * (gram F i i + gram F j j + 2 * gram F i j) +
      ε * P/8 * (2*gram F i i + 2*gram F j j) +
      D.val o * (2*D.vec o i ^ 2 + 2*D.vec o j ^ 2) := by
  have hg : gram F j i = gram F i j := congrArg (fun A : Matrix V V ℝ => A i j) (gram_sym F)
  have hl := g.upper_form h (Pi.single i 1 + Pi.single j 1)
  simp [mulVec_add,add_dotProduct,dotProduct_add,Frame.coef,a.diag,hg,a.symm j i] at hl
  have he := (gram_psd F).dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp [mulVec_sub,sub_dotProduct,dotProduct_sub,hg] at he
  linarith [mul_le_mul_of_nonneg_left he (mul_nonneg g.eps g.pos.le),
    mul_nonneg g.top.le (sq_nonneg (D.vec o i - D.vec o j))]

end Bounded

end Reader
end ConnectedDS
