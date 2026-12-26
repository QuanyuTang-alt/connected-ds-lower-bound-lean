module

public import ConnectedDS.Estimates
import Mathlib.Tactic.Positivity

public section
open Real Filter
namespace ConnectedDS

/-- The last step of the proof. The inputs here are finite graph families
and uniform bounds on their sizes. The hypotheses are supplied
by the construction in the final assembly. -/
theorem lower_bound_of_families {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (families : ∀ᶠ N : ℕ in atTop, ∃ n m k : ℕ, ∃ F : Fin k → SimpleGraph (Fin N),
      1 ≤ n ∧ n ≤ N ∧ (N : ℝ) - n ≤ A * N / √(log N) ∧
      (2 : ℝ) ^ ((n.choose 2 : ℝ) - B * n * log n ^ 3) ≤ m ∧
      m ≤ 2 * k ∧ (∀ i, (F i).Connected) ∧ (∀ i, IsDS (F i)) ∧
      Function.Injective (fun i => adjPoly (F i))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      (2 : ℝ) ^ ((N.choose 2 : ℝ) - C * (N : ℝ)^2 / √(log N)) ≤ (connectedCount N : ℝ) := by
  refine ⟨A + 24 * B + 1, by positivity, ?_⟩
  obtain ⟨N₀, h₀⟩ := exists_nat_gt (exp 1)
  filter_upwards [families, eventually_ge_atTop N₀] with N fam hN
  obtain ⟨n, m, k, F, hn, hle, hsize, hcore, hk, hc, hd, hi⟩ := fam
  have hlog : 1 ≤ log N := by
    have h : exp 1 ≤ N := h₀.le.trans (by exact_mod_cast hN)
    exact (le_log_iff_exp_le ((exp_pos 1).trans_le h)).mpr h
  have hcount : k ≤ connectedCount N := by
    simpa only [Nat.card_fin] using connectedCount_ge_of_distinct F hc hd hi
  exact lower_of_survivors hn hle hlog hB hsize hcore
    (hk.trans (Nat.mul_le_mul_left 2 hcount))

end ConnectedDS
