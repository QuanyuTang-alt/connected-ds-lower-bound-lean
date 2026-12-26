module

public import ConnectedDS.Separation
public import ConnectedDS.RareDivisors
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
open Finset Module Polynomial
open scoped Classical
noncomputable section
namespace ConnectedDS
variable {V α β γ J E : Type} [Fintype α] [Fintype β] [Fintype J] [Fintype E]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

theorem double_count_filter {ι : Type} (S : Finset ι) (r : α → ι → Prop)
    [∀ i, DecidablePred (r i)] [∀ x, DecidablePred (fun i => r i x)] :
    ∑ i, ((S.filter (r i)).card : ℝ) =
      ∑ x ∈ S, ((univ.filter (fun i => r i x)).card : ℝ) := by
  simp only [← Finset.sum_boole]
  rw [sum_comm]

/-- Average first over the affine parameter, with the kernel container
fixed, then over the independently sampled divisor. -/
theorem projection_average {m D a b d p P : ℕ} [Fact p.Prime] {H ε ρ : ℝ}
    (S : Finset V) (hs : S.card ≤ m) (hc : m < b ^ a) (hd : a * b ≤ D)
    (g : α → β → V → γ) {z : β → ℚ} (hz : Function.Injective z)
    (U : α → Submodule ℚ V)
    (data : ∀ i, AffineData S (U i) z (g i) E H)
    (budget : AffineBudget m (finrank ℚ V * D) P (Fintype.card β) H ε)
    {F : α → ℤ[X]} (rare : RareDivisors F p d ρ)
    (f : J → V →ₗ[ℚ] ℚ[X])
    (witness : ∀ i, ∀ v ∈ U i, v ≠ 0 →
      ∃ j, f j v ≠ 0 ∧ (f j v).natDegree ≤ d ∧ ratPoly (F i) ∣ f j v) :
    ∑ u : α × β, (loss S (g u.1 u.2) : ℝ) ≤
      Fintype.card (α × β) * ((Fintype.card J * (p : ℝ)^a * ρ + 2 * ε) * S.card) := by
  obtain ⟨T,ht,hi⟩ := separation S (hs.trans_lt hc) hd
  let r := fun i x => T x ⊓ U i ≠ ⊥
  have hf (x : V) (hx : x ∈ S) :
      ((univ.filter (fun i => r i x)).card : ℝ) ≤
        Fintype.card J * ((p : ℝ)^a * (Fintype.card α * ρ)) :=
    rare.transverse (T x) (ht x hx).le U f witness
  have he : ∑ i, ((S.filter (r i)).card : ℝ) ≤
      S.card * (Fintype.card J * ((p : ℝ)^a * (Fintype.card α * ρ))) := by
    rw [double_count_filter S r]
    exact (sum_le_sum hf).trans_eq (by rw [sum_const,nsmul_eq_mul])
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  refine (sum_le_sum (fun i _ => (data i).bound hz hs budget hi)).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add he le_rfl) (Nat.cast_nonneg _)).trans ?_
  exact le_of_eq (by ring)

end ConnectedDS
