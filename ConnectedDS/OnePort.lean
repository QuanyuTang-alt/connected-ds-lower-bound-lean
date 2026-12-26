module

public import ConnectedDS.TotalLeak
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
    (hs : ∑ i, (s i:ℝ) = ∑ i, (p i:ℝ))

include b c a d hn hs

theorem single :
    (∀ i, load A i = 1) ∧ P * D.leak w ≤ 2 * Fintype.card H := by
  have hh := squeeze_spill c.rho.le c.tiny c.few
    (mul_nonneg c.pos.le (D.leak_ge c.positive w)) (sum_nonneg (fun i _ => load_ge A i))
    (Nat.cast_nonneg _) (by simpa only [← mul_assoc] using b.variance_total c a d hn)
    (by simpa only [← mul_assoc] using b.mean_total c a d hn hs)
  exact ⟨total_rigid A (islands_live c d hn b) hh.1, hh.2⟩

theorem coarse (i : H) : ∃ j, |D.val (w i) - (s j:ℝ)| ≤ 10*((Fintype.card H:ℝ)+1) := by
  obtain ⟨h1,h2⟩ := b.single c a d hn hs
  let h := (Fintype.card H:ℝ)
  have hh : 0 ≤ h := Nat.cast_nonneg _
  have hk : w i ∈ islands w := mem_image_of_mem _ (mem_univ _)
  have h3 : P * D.spill (w i) ≤ 2*h :=
    (mul_le_mul_of_nonneg_left (single_le_sum
      (fun j _ => D.spill_ge c.positive j) hk) c.pos.le).trans h2
  have h4 : 1/2 ≤ ∑ j, D.portion j (w i) := by
    have h0 : D.spill (w i) ≤ 1/2 := by
      apply le_of_mul_le_mul_left _ c.pos
      linarith [show 1000*h < P from c.min]
    rw [Frame.spill] at h0
    linarith
  by_contra! he
  have hm (j : H) : (10*(h+1))^2 * D.portion j (w i) ≤ 4*h := by
    have hv := D.portion_mid c.positive j (w i)
    rw [load_eq c.bits,h1,mul_one] at hv
    have hd : (10*(h+1))^2 ≤ (D.val (w i) - s j)^2 := by
      rw [← sq_abs (D.val (w i) - (s j:ℝ))]
      exact pow_le_pow_left₀ (by positivity) (he j).le 2
    apply (mul_le_mul_of_nonneg_right hd (D.portion_ge j _)).trans
    linarith [mul_le_mul_of_nonneg_right (c.two j) (D.spill_ge c.positive (w i))]
  have ht := sum_le_sum (s := univ) (fun j _ => hm j)
  rw [← Finset.mul_sum,sum_const,card_univ,nsmul_eq_mul] at ht
  change _ ≤ h * (4*h) at ht
  linarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg (10*(h+1))),sq_nonneg h]

end Bands

theorem choose_port (c : Narrow s A P ρ) (hl : ∀ i, load A i = 1) :
    ∃ f : H → U, ∀ u i, A u i = if u = f i then 1 else 0 := by
  have hf (i : H) : ∃ u, links A i = {u} := by
    apply card_eq_one.mp
    have h := hl i
    unfold load at h
    exact_mod_cast h
  choose f hf using hf
  refine ⟨f,fun u i => ?_⟩
  have he : A u i = 1 ↔ u = f i := by
    have hh : u ∈ links A i ↔ u = f i := by rw [hf,mem_singleton]
    simpa [links] using hh
  split_ifs with h
  · exact he.mpr h
  exact (c.bits _ _).resolve_right (mt he.mp h)

theorem match_order {d : H → ℝ} (hp : ∀ i j, i ≠ j →
    100 * ((Fintype.card H:ℝ)+1) ≤ |(p i:ℝ) - p j|)
    (hv : ∀ i, |d i - (p i+1:ℝ)| ≤ 1)
    (hc : ∀ i, ∃ j, |d i - (s j:ℝ)| ≤ 10*((Fintype.card H:ℝ)+1)) :
    ∃ e : H ≃ H, ∀ i, |d i - (s (e i):ℝ)| ≤ 10*((Fintype.card H:ℝ)+1) := by
  choose f hf using hc
  have hi : Function.Injective f := by
    intro i j he
    by_contra hn
    have h1 := abs_le.mp (hf i)
    rw [he] at h1
    have h2 := abs_le.mp (hf j)
    have h3 := abs_le.mp (hv i)
    have h4 := abs_le.mp (hv j)
    rcases le_abs.mp (hp i j hn) with h|h <;>
      linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card H)]
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,rfl⟩),hf⟩

end Reader
end ConnectedDS
