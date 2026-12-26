module

public import ConnectedDS.Leak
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

namespace Bands
variable (b : Bands D.val o w p P ρ) (c : Narrow s A P ρ)
    (a : Binary (plug s B A)) (d : DenseTop D o n) (hn : 100*P ≤ n)

include b c a d hn

theorem variance_total :
    (1-2*ρ)*(∑ i, load A i) ≤ (1+7*ρ)*P * D.leak w := by
  have hh := sum_le_sum (s := univ) (fun i _ => b.variance_estimate c a d hn i)
  simp only [sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,D.leak_eq c.positive b.inj] at hh
  have hs : ∑ i, (s i:ℝ)*load A i ≤ 2*P * (ρ*P) := by
    refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (c.two i) (load_ge A i)) ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left c.total (by linarith [c.pos])
  apply le_of_mul_le_mul_left _ c.pos
  linarith only [hh,mul_le_mul_of_nonneg_right hs (D.leak_ge c.positive w)]

omit a d hn in
theorem island_mean :
    (∑ k ∈ islands w, ∑ i, D.val k * D.portion i k) + (1-ρ)*P * D.leak w ≤
      ∑ i, ((p i:ℝ)+1+ρ) := by
  have ht : (∑ k ∈ islands w, D.val k) = ∑ i, D.val (w i) := by
    rw [islands,sum_image b.inj.injOn]
  refine le_trans ?_ (show (∑ k ∈ islands w, D.val k) ≤ _ by
    rw [ht]
    exact sum_le_sum (fun i _ => by linarith [(abs_le.mp (b.slots i)).2]))
  rw [Frame.leak,Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro k hk
  have hs := mul_le_mul_of_nonneg_right (b.mid k hk) (D.spill_ge c.positive k)
  rw [← Finset.mul_sum]
  unfold Frame.spill at *
  linarith

theorem mean_total (hs : ∑ i, (s i:ℝ) = ∑ i, (p i:ℝ)) :
    (1-2*ρ)*P * D.leak w ≤ (1+ρ)*Fintype.card H + ρ*(∑ i, load A i) := by
  have hh := sum_le_sum (s := univ) (fun i _ => b.tail_mean c a d hn i)
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,D.leak_eq c.positive b.inj,sum_comm] at hh
  have hl := b.island_mean c
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul] at hl
  have he : ∑ k, ∑ i, D.val k * D.portion i k = ∑ i, (p i:ℝ) := by
    rw [sum_comm,← hs]
    exact sum_congr rfl (fun i _ => D.portion_mean (c.positive i))
  rw [← sum_add_sum_compl (islands w)] at he
  linarith only [hh,he,hl]

end Bands

theorem squeeze_spill {ρ L R h : ℝ} (hr : 0 ≤ ρ) (ht : ρ ≤ 1/10000)
    (hs : 1000*h*ρ < 1) (hl : 0 ≤ L) (hR : 0 ≤ R) (hh : 0 ≤ h)
    (hv : (1-2*ρ)*R ≤ (1+7*ρ)*L)
    (hm : (1-2*ρ)*L ≤ (1+ρ)*h + ρ*R) : R < h+1 ∧ L ≤ 2*h := by
  have h1 := mul_le_mul_of_nonneg_right ht hR
  have h2 := mul_le_mul_of_nonneg_right ht hl
  have h3 := mul_le_mul_of_nonneg_right ht hh
  have he : R ≤ 2*h := by linarith
  have ht' : L ≤ 2*h := by linarith
  exact ⟨by linarith [mul_le_mul_of_nonneg_left he hr,mul_le_mul_of_nonneg_left ht' hr],ht'⟩

theorem load_integer (A : Matrix U H ℝ) : ∑ i, load A i = (↑(∑ i, (links A i).card) : ℝ) := by
  simp [load]

theorem total_rigid (A : Matrix U H ℝ) (hl : ∀ i, 1 ≤ load A i)
    (hu : ∑ i, load A i < (Fintype.card H:ℝ) + 1) : ∀ i, load A i = 1 := by
  have hh : ∑ i, load A i ≤ (Fintype.card H:ℝ) := by
    rw [load_integer] at hu ⊢
    exact_mod_cast (Nat.le_of_lt_succ (show ∑ i, (links A i).card < Fintype.card H + 1 by
      exact_mod_cast hu))
  intro i
  apply le_antisymm _ (hl i)
  have he : load A i - 1 ≤ ∑ j, (load A j-1) :=
    single_le_sum (fun j _ => sub_nonneg.mpr (hl j)) (mem_univ _)
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at he
  linarith

end Reader
end ConnectedDS
