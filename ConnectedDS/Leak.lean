module

public import ConnectedDS.VarianceTop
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

namespace Frame
variable (D : Frame (plug s B A) I)

@[expose] def leak (w : H → I) := ∑ k ∈ islands w, D.spill k
@[expose] def tail (w : H → I) (i : H) := ∑ k ∈ (islands w)ᶜ, D.portion i k

theorem leak_eq (hs : ∀ i, 0 < s i) (hw : Function.Injective w) :
    ∑ i, D.tail w i = D.leak w := by
  have he (i : H) :
      D.tail w i = 1 - ∑ k ∈ islands w, D.portion i k := by
    rw [eq_sub_iff_add_eq,add_comm,tail,sum_add_sum_compl]
    exact D.portion_sum (hs i)
  have hc : (islands w).card = Fintype.card H := by
    rw [islands,card_image_of_injective _ hw,card_univ]
  simp_rw [he,leak,spill,sum_sub_distrib]
  rw [sum_comm,sum_const,sum_const,hc,card_univ]

theorem leak_ge (hs : ∀ i, 0 < s i) (w : H → I) : 0 ≤ D.leak w :=
  sum_nonneg (fun j _ => D.spill_ge hs j)

end Frame

namespace Bands
variable (b : Bands D.val o w p P ρ) (c : Narrow s A P ρ)
    (a : Binary (plug s B A)) (d : DenseTop D o n) (hn : 100*P ≤ n)

theorem outside_sum {f : I → ℝ} (k : I) (S : Finset I) (R : ℝ) (h1 : f k ≤ R)
    {L : ℝ} {y : I → ℝ} (h2 : ∀ j ∈ S, j ≠ k → f j ≤ L * y j) (h0 : 0 ≤ L)
    (hy : 0 ≤ y k) (hr : 0 ≤ R) :
    ∑ j ∈ S, f j ≤ L * ∑ j ∈ S, y j + R := by
  have hh (j : I) (hj : j ∈ S) : f j ≤ L*y j + if j = k then R else 0 := by
    split_ifs with he
    · subst j; linarith [mul_nonneg h0 hy]
    simpa using h2 j hj he
  refine (sum_le_sum hh).trans ?_
  rw [sum_add_distrib,← Finset.mul_sum,sum_ite_eq']
  split_ifs <;> linarith

include b c a d hn

theorem tail_mean (i : H) :
    ∑ k ∈ (islands w)ᶜ, D.val k * D.portion i k ≤ ρ*P * D.tail w i + ρ * load A i := by
  refine outside_sum (f := fun k => D.val k * D.portion i k) (y := D.portion i) o _ _ (c.mean_top a d hn i) ?_ (mul_nonneg c.rho.le c.pos.le)
    (D.portion_ge i o) (mul_nonneg c.rho.le (load_ge A i))
  intro k hk he
  exact mul_le_mul_of_nonneg_right (abs_le.mp (b.small k (mem_compl.mp hk) he)).2
    (D.portion_ge i k)

theorem tail_variance (i : H) :
    ∑ k ∈ (islands w)ᶜ, (D.val k - s i)^2 * D.portion i k ≤
      (1+5*ρ)*P^2 * D.tail w i + ρ*P * load A i := by
  have h1 : 0 ≤ (1+5*ρ)*P^2 := mul_nonneg (by linarith [c.rho]) (sq_nonneg _)
  refine outside_sum (f := fun k => (D.val k - s i)^2 * D.portion i k) (y := D.portion i)
    o _ _ (c.variance_top a d hn i) ?_ h1
    (D.portion_ge i o) (mul_nonneg (mul_nonneg c.rho.le c.pos.le) (load_ge A i))
  intro k hk he
  exact mul_le_mul_of_nonneg_right (small_variance c i (b.small k (mem_compl.mp hk) he))
    (D.portion_ge i k)

theorem variance_estimate (i : H) :
    (1-ρ)*P * load A i ≤ (s i:ℝ)*load A i*D.leak w +
      ((1+5*ρ)*P^2 * D.tail w i + ρ*P * load A i) := by
  apply (mul_le_mul_of_nonneg_right (c.lower i) (load_ge A i)).trans
  have hh := D.portion_variance (c.positive i)
  rw [load_eq c.bits] at hh
  conv_lhs => rw [← hh,← sum_add_sum_compl (islands w)]
  apply add_le_add _ (b.tail_variance c a d hn i)
  rw [Frame.leak,Finset.mul_sum]
  apply sum_le_sum
  intro k _
  rw [← load_eq c.bits]
  exact D.portion_mid c.positive i k

end Bands

end Reader
end ConnectedDS
