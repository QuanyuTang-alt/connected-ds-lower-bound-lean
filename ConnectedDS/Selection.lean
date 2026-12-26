module

public import ConnectedDS.Estimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

public section
open scoped Classical
open Real Filter

namespace ConnectedDS

/-- At sufficiently large orders the loss in the separation step compensates
for an exponential difference between the comparison and generating families. -/
theorem eventual_loss_ratio (a c : ℝ) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, ∀ X Y : ℝ, 0 ≤ Y → X ≤ exp (a * N) * Y →
      4 * exp (-c * N * √(log N)) * X ≤ Y := by
  obtain ⟨M, hM⟩ := exists_nat_gt (exp (((a + 4) / c) ^ 2))
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop 1] with N hN hn
  intro X Y hY hX
  have hn' : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hp : (0 : ℝ) < N := by linarith
  have hl := (le_log_iff_exp_le hp).mpr
    (hM.le.trans (show (M : ℝ) ≤ N by exact_mod_cast hN))
  have hs : (a + 4) / c ≤ √(log N) :=
    le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hl)
  have hsc := (div_le_iff₀ hc).mp hs
  have hte : -c * N * √(log N) + a * N ≤ -(4 : ℝ) := by
    nlinarith only [mul_le_mul_of_nonneg_right hsc hp.le, hn']
  have he : 4 * exp (-c * N * √(log N) + a * N) ≤ 1 := by
    calc
      _ ≤ 4 * exp (-4) := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hte) (by norm_num)
      _ ≤ 1 := by
        rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos 4)]
        linarith [Real.add_one_le_exp 4]
  calc
    _ ≤ 4 * exp (-c * N * √(log N)) * (exp (a * N) * Y) :=
      mul_le_mul_of_nonneg_left hX (by positivity)
    _ = 4 * exp (-c * N * √(log N) + a * N) * Y := by rw [exp_add]; ring
    _ ≤ Y := mul_le_of_le_one_left hY he

/-- Select one outcome in a finite probability space, allowing its actual
loss to be bounded by the sum of losses over all possible common parts. -/
theorem choose_outcome {Ω : Type} (s : Finset Ω) (hs : s.Nonempty)
    (loss total : Ω → ℕ) (bound : ℝ)
    (hle : ∀ w ∈ s, loss w ≤ total w)
    (hmean : ∑ w ∈ s, (total w : ℝ) ≤ s.card * bound) :
    ∃ w ∈ s, (loss w : ℝ) ≤ bound := by
  by_contra! h
  have hlt : ∑ _w ∈ s, bound < ∑ w ∈ s, (total w : ℝ) := by
    apply Finset.sum_lt_sum_of_nonempty hs
    intro w hw
    exact (h w hw).trans_le (by exact_mod_cast hle w hw)
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  exact hmean.not_gt hlt

/-- Keep the generating inputs whose coefficient lists are determined by
the evaluation among every coefficient list in the comparison set. -/
theorem select_unique {α β γ : Type} (B : Finset α) (L : Finset β)
    (code : α → β) (evaluate : β → γ)
    (inside : ∀ i ∈ B, code i ∈ L)
    (inj : Set.InjOn code B)
    (small : 4 * (L.card - (L.image evaluate).card) ≤ B.card) :
    ∃ S : Finset α, S ⊆ B ∧ B.card ≤ 2 * S.card ∧
      ∀ i ∈ S, ∀ b ∈ L, evaluate b = evaluate (code i) → b = code i := by
  let bad := L.filter fun b => ∃ c ∈ L, c ≠ b ∧ evaluate c = evaluate b
  let D := B.filter fun i => code i ∈ bad
  have hD : D ⊆ B := Finset.filter_subset _ _
  have hsub : D.image code ⊆ bad := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
    exact (Finset.mem_filter.mp hi).2
  have hcard : D.card ≤ bad.card := by
    rw [← Finset.card_image_of_injOn (f := code) (s := D)
      (fun _ hi _ hj => inj (hD hi) (hD hj))]
    exact Finset.card_le_card hsub
  refine ⟨B \ D, Finset.sdiff_subset, ?_, ?_⟩
  · have hc : bad.card ≤ 2 * (L.card - (L.image evaluate).card) :=
      collision_bound L evaluate
    rw [Finset.card_sdiff_of_subset hD]
    omega
  · intro i hi b hb he
    obtain ⟨hiB, hiD⟩ := Finset.mem_sdiff.mp hi
    by_contra hne
    exact hiD (Finset.mem_filter.mpr ⟨hiB, Finset.mem_filter.mpr
      ⟨inside i hiB, b, hb, hne, he⟩⟩)

end ConnectedDS
