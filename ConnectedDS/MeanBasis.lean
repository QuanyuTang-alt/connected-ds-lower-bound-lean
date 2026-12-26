module

public import ConnectedDS.Volume
public import ConnectedDS.MinorBound
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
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

@[expose] def bases (V J : Type) [Fintype V] [Fintype J] :=
  powersetCard (Fintype.card J) (univ : Finset V)

theorem mem_bases {b : Finset V} : b ∈ bases V J ↔ b.card = Fintype.card J := by
  simp [bases,mem_powersetCard]

theorem gram_psd (F : Matrix V J ℝ) : (gram F).PosSemidef := by
  simpa [gram,conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose F

theorem mass (h : Fᵀ * F = 1) :
    ∑ b ∈ bases V J, minor (gram F) b = 1 := by
  simpa [gram,bases] using inclusion F h ∅

theorem average (h : Fᵀ * F = 1) (f : V → ℝ) :
    ∑ b ∈ bases V J, minor (gram F) b * ∑ i ∈ b, f i =
      ∑ i, gram F i i * f i := by
  have hs (i : V) : (∑ b ∈ bases V J, if i ∈ b then minor (gram F) b else 0) =
      gram F i i := by simpa [gram,bases] using inclusion F h {i}
  have hh (b : Finset V) : ∑ i ∈ b, f i = ∑ i, if i ∈ b then f i else 0 := by
    rw [← sum_filter];simp
  simp_rw [hh,Finset.mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← hs i,Finset.sum_mul]
  simp only [ite_mul,zero_mul]

theorem total (h : Fᵀ * F = 1) : ∑ i, gram F i i = (Fintype.card J : ℝ) := by
  have ha := (average h (fun _ => 1)).symm
  simp only [sum_const, nsmul_eq_mul,mul_one] at ha
  rw [ha,← one_mul (Fintype.card J : ℝ), ← mass h,sum_mul]
  apply sum_congr rfl
  intro b hb
  rw [mem_bases.mp hb]

theorem mean_exists (h : Fᵀ * F = 1) (f : V → ℝ) :
    ∃ b ∈ bases V J, 0 < minor (gram F) b ∧
      ∑ i, gram F i i * f i ≤ ∑ i ∈ b, f i := by
  by_contra! hn
  let a := ∑ i, gram F i i * f i
  have hw := mass h
  have hp : ∃ b ∈ bases V J, 0 < minor (gram F) b := by
    by_contra! he
    have := sum_nonpos he
    linarith
  have hlt : ∑ b ∈ bases V J, minor (gram F) b * ∑ i ∈ b, f i <
      ∑ b ∈ bases V J, minor (gram F) b * a := by
    refine sum_lt_sum (fun b hb => ?_) ?_
    · rcases (minor_ge (gram_psd F) b).eq_or_lt with he|he
      · rw [← he,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (hn b hb he).le he.le
    · obtain ⟨b,hb,hp⟩ := hp
      exact ⟨b,hb,mul_lt_mul_of_pos_left (hn b hb hp) hp⟩
  rw [average h,← sum_mul, hw, one_mul] at hlt
  exact lt_irrefl _ hlt

end Reader
end ConnectedDS
