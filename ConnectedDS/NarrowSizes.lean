module

public import ConnectedDS.ClumpSizes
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

variable {F : Matrix V J ℝ} {Z ε δ : ℝ}

theorem plug_degree (s : H → ℕ) (B : Matrix U U ℝ) (A : Matrix U H ℝ)
    (hb : ∀ u i, A u i = 0 ∨ A u i = 1) (i : H) (j : Fin (s i)) :
    deg (plug s B A) (.inr ⟨i,j⟩) = load A i + s i := by
  have hh : deg (plug s B A) (.inr ⟨i,j⟩) = (plug s B A *ᵥ 1) (.inr ⟨i,j⟩) := by
    simp [deg,mulVec,dotProduct]
  rw [hh,inner_action,← load_eq hb]
  congr 1
  · rw [dotProduct,dotProduct]
    apply sum_congr rfl
    intro u _
    rcases hb u i with h|h <;> simp [h,exterior]
  · simp [piece]

namespace Clusters
variable (C : Clusters M F Z U H)

theorem degree (i : H) (j : Fin (C.p i)) :
    deg M (C.e (.inr ⟨i,j⟩)) = load C.A i + C.p i := by
  rw [← plug_degree C.p C.B C.A C.bits i j,← C.form]
  exact (C.e.sum_comp (fun v => M (C.e (.inr ⟨i,j⟩)) v)).symm

theorem upper (t : Limits n P ε δ ρ Z (Fintype.card H)) (d : Spread M F P ε δ) (i : H) :
    (C.p i:ℝ) ≤ (1+2*ε)*P :=
  t.up (Nat.cast_nonneg _) (C.projection i ⟨0,C.pos i⟩) (d.low _)

theorem load_bound {E : Frame M I} (a : Binary M) (h : Support M F Z)
    (g : Bounded E o P ε) (d : DenseTop E o n)
    (t : Limits n P ε δ ρ Z (Fintype.card H))
    (i : H) (hl : (1-δ)*P ≤ C.p i) : load C.A i ≤ 10*δ*P := by
  let j : Fin (C.p i) := ⟨0,C.pos i⟩
  let v := C.e (.inr ⟨i,j⟩)
  have hv : 0 ≤ gram F v v := (gram_psd F).diag_nonneg
  have h1 : P*gram F v v ≤ 1+2*δ := by
    have hw := (mul_le_mul_of_nonneg_right hl hv).trans_eq (C.projection i j)
    apply le_of_mul_le_mul_left _ (show 0 < 1-δ by linarith [t.tiny])
    nlinarith [t.delta,t.tiny]
  have h2 := g.small_top h d a t.high t.cover (show P*gram F v v ≤ 2 by linarith [t.tiny])
  have h3 : E.val o^2*E.vec o v^2 ≤ δ*P := by
    linarith [mul_le_mul_of_nonneg_left h2 g.top.le,
      mul_le_mul_of_nonneg_right d.high t.eps,t.rare,mul_nonneg t.delta.le t.pos.le]
  have h4 : (P+ε*P/8)^2 ≤ (1+δ)*P^2 := by
    have he : (1+ε/8)^2 ≤ 1+δ := by nlinarith [t.eps_le,t.tiny,t.eps]
    linarith [mul_le_mul_of_nonneg_right he (sq_nonneg P)]
  have h5 := mul_le_mul_of_nonneg_left h1
    (show 0 ≤ (1+δ)*P from mul_nonneg (by linarith [t.delta]) t.pos.le)
  have h6 := sharp_square a g h v
  have hd : deg M v = load C.A i + C.p i := C.degree i j
  have h7 : (1+δ)*(1+2*δ) ≤ 1+4*δ := by nlinarith [t.tiny,t.delta]
  linarith only [hl,hd,h3,h5,h6,mul_le_mul_of_nonneg_right h4 hv,
    mul_le_mul_of_nonneg_right h7 t.pos.le,mul_nonneg t.delta.le t.pos.le]

theorem narrow {E : Frame M I} (a : Binary M) (h : Support M F Z)
    (g : Bounded E o P ε) (d : DenseTop E o n)
    (t : Limits n P ε δ ρ Z (Fintype.card H))
    (hs : (Fintype.card H:ℝ) * P ≤ ∑ i, (C.p i:ℝ)) : Narrow C.p C.A P ρ := by
  have hd := g.spread h d a t.high t.cover t.tiny
  have hu := C.upper t hd
  have hl := total_to_lower t hs hu
  refine ⟨t.pos,t.growth,t.thin,t.little,t.count,?_,?_,C.bits,?_⟩
  · intro i
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith [t.delta_le]) t.pos.le) (hl i)
  · intro i
    exact (hu i).trans (mul_le_mul_of_nonneg_right
      (by linarith [t.eps_le,t.slack,t.delta,mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card H)) t.delta.le]) t.pos.le)
  have hh := sum_le_sum (s := univ) fun i _ => C.load_bound a h g d t i (hl i)
  rw [sum_const,card_univ,nsmul_eq_mul] at hh
  linarith [mul_le_mul_of_nonneg_right t.slack t.pos.le, mul_nonneg t.delta.le t.pos.le,
    mul_nonneg t.growth.le t.pos.le]

end Clusters

end Reader
end ConnectedDS
