module

public import ConnectedDS.Response
import Mathlib.Tactic.Positivity

public section
open Filter Matrix Polynomial
open scoped Classical
noncomputable section
namespace ConnectedDS
variable {K V : Type}

namespace KernelData

@[expose] def difference (H J : KernelData K) : KernelData K where
  den := H.den * J.den
  num := J.den • H.num - H.den • J.num
  nz := mul_ne_zero H.nz J.nz

theorem difference_value (H J : KernelData K) :
    ∀ᶠ t in atTop, (H.difference J).value t = H.value t - J.value t := by
  filter_upwards [eventually_ev_ne H.nz, eventually_ev_ne J.nz] with t ht hu
  ext i j
  simp only [value, difference, Matrix.smul_apply, Matrix.map_apply, Matrix.sub_apply,
    smul_eq_mul, map_sub, map_mul]
  field_simp

theorem Bound.difference {H J : KernelData K} {d e : ℕ} {b c : ℝ}
    (h : H.Bound d b) (g : J.Bound e c) :
    (H.difference J).Bound (d + e) (2 * (b * c)) := by
  have hb := h.den.nonneg
  have hc := g.den.nonneg
  constructor
  · exact (h.den.mul g.den).mono le_rfl (by simpa [two_mul] using
      (le_add_of_nonneg_left (mul_nonneg hb hc) : b * c ≤ b * c + b * c))
  · intro i j
    simp only [KernelData.difference, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, two_mul]
    apply Fits.sub
    · simpa [Nat.add_comm e d, mul_comm c b] using g.den.mul (h.num i j)
    · exact h.den.mul (g.num i j)

end KernelData
variable [Fintype K] [DecidableEq K]
namespace Substitution

@[expose] def diagKernel (z : Substitution K) : KernelData K where
  den := ∏ i, z.den i
  num := diagonal (fun i => ∏ j, if j = i then z.num i else z.den j)
  nz := Finset.prod_ne_zero_iff.mpr fun i _ => z.nz i

theorem diagKernel_value (z : Substitution K) :
    ∀ᶠ t in atTop, z.diagKernel.value t = diagonal (z.value t) := by
  have hn : ∀ᶠ t in atTop, ∀ i, ev t (z.den i) ≠ 0 :=
    eventually_all.mpr fun i => eventually_ev_ne (z.nz i)
  filter_upwards [hn, eventually_ev_ne z.diagKernel.nz] with t ht hu
  apply (inv_smul_eq_iff₀ hu).mpr
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [diagKernel, Matrix.map_apply, diagonal_apply_eq, Matrix.smul_apply,
      smul_eq_mul, map_prod, value]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
      ← Finset.prod_erase_mul _ (fun k => ev t (z.den k)) (Finset.mem_univ i)]
    rw [ite_eq_left rfl, mul_assoc, mul_div_cancel₀ _ (ht i)]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by rw [ite_eq_right (Finset.mem_erase.mp hk).1]
  · simp [diagKernel, diagonal_apply_ne _ hij]

theorem Bound.diagKernel {z : Substitution K} {d : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (h : z.Bound d b) : z.diagKernel.Bound (Fintype.card K * d) (b ^ Fintype.card K) := by
  have hf : ∀ p : K → ℤ[X], (∀ i, Fits (p i) d b) →
      Fits (∏ i, p i) (Fintype.card K * d) (b ^ Fintype.card K) := by
    intro p hp
    simpa using Fits.prod (s := Finset.univ) (D := fun _ => d) (B := fun _ => b)
      (fun i _ => hp i)
  constructor
  · exact hf _ h.den
  · intro i j
    simp only [Substitution.diagKernel, diagonal_apply]
    split
    · apply hf
      intro k
      split
      · exact h.num _
      · exact h.den _
    · exact Fits.zero (pow_nonneg hb _)

end Substitution

namespace Marked
variable [Fintype V] [DecidableEq V]

/-- The common part is represented using any one realizing attachment.
Other outcomes with this common part use exactly the same code. -/
@[expose] def common (P : Marked V K) (z : Substitution K) :=
  P.responseKernel.difference z.diagKernel

theorem common_value (P : Marked V K) (z : Substitution K) :
    ∀ᶠ t in atTop, (P.common z).value t = P.response t - diagonal (z.value t) := by
  filter_upwards [P.responseKernel.difference_value z.diagKernel, z.diagKernel_value]
    with t ht hu
  rw [common, ht, hu, P.responseKernel_value]

theorem common_bound (P : Marked V K) {z : Substitution K} {d : ℕ} {b : ℝ}
    (hb : 0 ≤ b) (h : z.Bound d b) :
    (P.common z).Bound (Fintype.card V + Fintype.card K * d)
      (2 * (((Fintype.card V : ℝ) + 1) ^ 2 *
        ((Nat.factorial (Fintype.card V) : ℝ) * 2 ^ Fintype.card V) * b ^ Fintype.card K)) :=
  P.responseKernel_bound.difference (h.diagKernel hb)

end Marked
end ConnectedDS
