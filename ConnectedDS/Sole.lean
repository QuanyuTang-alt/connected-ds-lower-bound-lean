module

public import ConnectedDS.MeanBasis
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Reader

set_option linter.unusedSectionVars false

variable {V J I : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  [Fintype I] [DecidableEq I]

variable {F : Matrix V J ℝ} {M : Matrix V V ℝ} {Z : ℝ}

theorem Support.entropy (h : Support M F Z) (hx : ∀ i, 0 < gram F i i) :
    ∑ i, gram F i i * (-Real.log (gram F i i)) ≤ Real.log Z := by
  obtain ⟨b,hb,hp,he⟩ := mean_exists h.orth (fun i => -Real.log (gram F i i))
  have hw : 1 ≤ Z * ∏ i ∈ b, gram F i i :=
    (h.lower (mem_bases.mp hb) hp).trans
      (mul_le_mul_of_nonneg_left (minor_le (gram_psd F) b) h.pos.le)
  have hl := Real.log_nonneg hw
  rw [Real.log_mul h.pos.ne' (prod_pos (fun i _ => hx i)).ne',
      Real.log_prod (fun i _ => (hx i).ne')] at hl
  apply he.trans
  rw [sum_neg_distrib]
  linarith

theorem choose_rows (h : Fᵀ * F = 1) {I : Finset V} {k : ℕ}
    (ht : (k:ℝ) - 1 < ∑ i ∈ I, gram F i i) :
    ∃ b ∈ bases V J, 0 < minor (gram F) b ∧
      ∃ s ⊆ b, s ⊆ I ∧ s.card = k := by
  obtain ⟨b,hb,hp,he⟩ := mean_exists h (fun i => if i ∈ I then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,nsmul_eq_mul,mul_one] at he
  have hc : k ≤ (b ∩ I).card := by
    by_contra! hn
    have he' : (((b ∩ I).card : ℝ) + 1) ≤ k := by exact_mod_cast hn
    linarith
  obtain ⟨s,hs,hs'⟩ := exists_subset_card_eq hc
  exact ⟨b,hb,hp,s,Subset.trans hs inter_subset_left,Subset.trans hs inter_subset_right,hs'⟩

structure Sole (F : Matrix V J ℝ) (Z : ℝ) (s b : Finset V) : Prop where
  sub : s ⊆ b
  size : b.card = Fintype.card J
  unit : Z * minor (gram F) b = 1
  exact_mass : Z * minor (gram F) s = 1
  unique : ∀ c : Finset V, c.card = Fintype.card J → s ⊆ c → minor (gram F) c ≠ 0 → c = b

theorem Support.sole (h : Support M F Z) {s b : Finset V} (hs : s ⊆ b)
    (hb : b ∈ bases V J) (hp : 0 < minor (gram F) b)
    (ht : Z * minor (gram F) s < 2) : Sole F Z s b := by
  let B := (bases V J).filter (fun c => s ⊆ c)
  let w := fun c => Z * minor (gram F) c
  have he : ∑ c ∈ B, w c = Z * minor (gram F) s := by
    unfold B w
    rw [← mul_sum,sum_filter]
    exact congrArg (Z * ·) (inclusion F h.orth s)
  have hi : b ∈ B := mem_filter.mpr ⟨hb,hs⟩
  have hw : ∀ c, 0 ≤ w c := fun c => mul_nonneg h.pos.le (minor_ge (gram_psd F) _)
  have hb' : 1 ≤ w b := h.lower (mem_bases.mp hb) hp
  have hu (c : Finset V) (hc : c.card = Fintype.card J) (hs' : s ⊆ c)
      (hc' : minor (gram F) c ≠ 0) : c = b := by
    by_contra hn
    have h1 : 1 ≤ w c :=
      h.lower hc (lt_of_le_of_ne (minor_ge (gram_psd F) c) (Ne.symm hc'))
    have h2 : w c ≤ ∑ a ∈ B.erase b, w a :=
      single_le_sum (fun a _ => hw a)
        (mem_erase.mpr ⟨hn,mem_filter.mpr ⟨mem_bases.mpr hc,hs'⟩⟩)
    rw [← he,← add_sum_erase B w hi] at ht
    linarith
  have eq : w b = Z * minor (gram F) s := by
    rw [← he,sum_eq_single_of_mem b hi]
    intro c hc hn
    obtain ⟨h1,h2⟩ := mem_filter.mp hc
    have hz := not_ne_iff.mp (mt (hu c (mem_bases.mp h1) h2) hn)
    simp [w,hz]
  have u : w b = 1 := by
    obtain ⟨n,hn⟩ := h.integral (mem_bases.mp hb)
    change w b = _ at hn
    have hl := eq.trans_lt ht
    rw [hn] at hb' hl ⊢
    exact_mod_cast (show n = 1 by
      have : n < 2 := by exact_mod_cast hl
      have : 1 ≤ n := by exact_mod_cast hb'
      omega)
  exact ⟨hs,mem_bases.mp hb,u,eq.symm.trans u,hu⟩

end Reader
end ConnectedDS
