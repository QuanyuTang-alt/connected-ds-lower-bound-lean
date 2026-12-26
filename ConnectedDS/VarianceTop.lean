module

public import ConnectedDS.Islands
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

namespace Narrow
variable (c : Narrow s A P ρ) (a : Binary (plug s B A)) (d : DenseTop D o n) (hn : 100*P ≤ n)
include c a d hn

theorem variance_top (i : H) :
    (D.val o - s i)^2 * D.portion i o ≤ ρ*P * load A i := by
  rw [D.portion_at (c.positive i)]
  have hb : ∀ j, exterior (D.vec o) j ^ 2 ≤ 9/n := by
    intro j
    apply (le_div_iff₀ d.pos).mpr
    rw [mul_comm]
    exact d.top_sq (.inl j) a
  have ha := links_bound c.bits _ hb i
  rw [← mul_div_assoc] at ha
  have he : (s i:ℝ) * (load A i ^ 2 * 9 / n) ≤ ρ*P * load A i := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ d.pos).mpr
    have h1 := mul_le_mul_of_nonneg_right (c.load_le i) (load_ge A i)
    have h2 : (s i:ℝ)*9 ≤ n := by linarith [c.two i,c.pos]
    linarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (load A i)),
      mul_le_mul_of_nonneg_right h1 d.pos.le]
  exact (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)).trans he

theorem mean_top (i : H) : D.val o * D.portion i o ≤ ρ * load A i := by
  have h1 : 5*P ≤ D.val o := by linarith [d.low,c.pos]
  have h2 : D.val o * P ≤ (D.val o - s i)^2 := by
    have h3 : D.val o / 2 ≤ D.val o - s i := by linarith [c.two i,c.pos]
    nlinarith [pow_le_pow_left₀ (by linarith [c.pos]) h3 2,c.pos]
  apply le_of_mul_le_mul_right _ c.pos
  linarith [mul_le_mul_of_nonneg_right h2 (D.portion_ge i o),c.variance_top a d hn i]
end Narrow

theorem islands_live (c : Narrow s A P ρ) (d : DenseTop D o n) (hn : 100*P ≤ n)
    (b : Bands D.val o w p P ρ) (i : H) : 1 ≤ load A i := by
  suffices he : (links A i).card ≠ 0 by
    unfold load
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr he)
  intro he
  have hh := D.portion_variance (c.positive i)
  rw [load_eq c.bits,load,he,Nat.cast_zero,mul_zero] at hh
  obtain ⟨k,hk⟩ : ∃ k, D.val k = s i := by
    by_contra! ht
    have hf (k : I) : D.portion i k = 0 := by
      have hz := (sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (sq_nonneg _) (D.portion_ge i j))).mp hh k (mem_univ _)
      exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr (ht k)))
    have hd := D.portion_sum (c.positive i)
    simp [hf] at hd
  by_cases h1 : k ∈ islands w
  · obtain ⟨j,_,rfl⟩ := mem_image.mp h1
    exact b.noninteger j (s i) hk
  have h2 : k ≠ o := by
    rintro rfl
    linarith [c.two i,d.low,c.pos]
  have hl := (abs_le.mp (b.small k h1 h2)).2
  linarith [c.half i,c.pos,mul_le_mul_of_nonneg_right c.tiny c.pos.le]

theorem small_variance {k : I} (c : Narrow s A P ρ)
    (i : H) (hl : |D.val k| ≤ ρ * P) :
    (D.val k - s i)^2 ≤ (1+5*ρ)*P^2 := by
  have h1 : 0 ≤ ρ*P := mul_nonneg c.rho.le c.pos.le
  have h2 : (D.val k - s i)^2 ≤ ((1+2*ρ)*P)^2 := by
    exact sq_le_sq' (by linarith [(abs_le.mp hl).1,c.upper i])
      (by linarith [(abs_le.mp hl).2,c.half i,c.pos])
  have h3 : (1+2*ρ)^2 ≤ 1+5*ρ := by nlinarith [c.tiny,c.rho]
  rw [mul_pow] at h2
  exact h2.trans (mul_le_mul_of_nonneg_right h3 (sq_nonneg _))

end Reader
end ConnectedDS
