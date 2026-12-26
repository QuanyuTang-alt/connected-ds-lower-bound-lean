module

public import ConnectedDS.GenericProjection
public import ConnectedDS.Differential

public section
open Module Finset
noncomputable section
namespace ConnectedDS

namespace Grid
variable {a b : ℕ}

@[expose] def point (i : Fin a → Fin b) (j : Fin a) : ℚ := (i j).val

/-- Products of univariate Lagrange factors give a large independent
family without requiring an exact count of total-degree monomials. -/
@[expose] def factor (i k : Fin b) (t : ℚ) := if k = i then 1 else t - k.val

@[expose] def poly (i : Fin a → Fin b) (x : Fin a → ℚ) : ℚ :=
  ∏ j : Fin a, ∏ k : Fin b, factor (i j) k (x j)

theorem low (i : Fin a → Fin b) : Low (a*b) (poly i) := by
  have hf (j : Fin a) (k : Fin b) : Low 1 (fun x : Fin a → ℚ => factor (i j) k (x j)) := by
    by_cases h : k = i j
    · simp only [factor, ite_eq_left h]
      exact Low.const _ _
    · simp only [factor, ite_eq_right h]
      let π : (Fin a → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj j
      exact (Low.linear π).sub (Low.const _ (k.val : ℚ))
  have hg (j : Fin a) : Low b (fun x : Fin a → ℚ => ∏ k : Fin b, factor (i j) k (x j)) := by
    simpa using Low.prod (s := univ) (p := fun k (x : Fin a → ℚ) => factor (i j) k (x j)) (fun k _ => hf j k)
  unfold poly
  simpa using Low.prod (s := univ) (p := fun j (x : Fin a → ℚ) => ∏ k : Fin b, factor (i j) k (x j))
    (fun j _ => hg j)

theorem diag (i : Fin a → Fin b) : poly i (point i) ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro j _
  apply prod_ne_zero_iff.mpr
  intro k _
  simp only [point, factor]
  split
  · exact one_ne_zero
  · rename_i h
    exact sub_ne_zero.mpr fun e => h (Fin.ext (Nat.cast_injective e.symm))

theorem off {i j : Fin a → Fin b} (h : i ≠ j) : poly i (point j) = 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp h
  apply prod_eq_zero (mem_univ k)
  apply prod_eq_zero (mem_univ (j k))
  simp [factor, point, Ne.symm hk]

end Grid

theorem low_sum {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι]
    {f : ι → V → ℚ} {d : ℕ} (h : ∀ i, Low d (f i)) (c : ι → ℚ) :
    Low d (fun x => ∑ i, c i * f i x) :=
  Low.sum (p := fun i x => c i * f i x) fun i _ => (h i).const_mul _

theorem rational_kernel {ι α : Type} [Fintype ι] [Fintype α]
    (L : (ι → ℚ) →ₗ[ℚ] α → ℚ) (h : Fintype.card α < Fintype.card ι) :
    ∃ c, c ≠ 0 ∧ L c = 0 := by
  by_contra! he
  have hi : Function.Injective L := by
    intro a b hab
    by_contra hne
    exact he _ (sub_ne_zero.mpr hne) (by rw [map_sub, hab, sub_self])
  have hd := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi, Module.finrank_pi] at hd
  exact h.not_ge hd

theorem low_vanishing {ι : Type} [Fintype ι] {a b : ℕ} (x : ι → Fin a → ℚ)
    (h : Fintype.card ι < b ^ a) :
    ∃ f, Low (a*b) f ∧ (∀ i, f (x i) = 0) ∧ ∃ y, f y ≠ 0 := by
  classical
  let L : ((Fin a → Fin b) → ℚ) →ₗ[ℚ] (ι → ℚ) :=
    { toFun := fun c j => ∑ i, c i * Grid.poly i (x j)
      map_add' := by intro c d; ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro r c; ext j; simp [mul_assoc, Finset.mul_sum] }
  obtain ⟨c, hc, hL⟩ := rational_kernel L (by simpa)
  refine ⟨_, low_sum (Grid.low (a := a) (b := b)) c, fun j => congrFun hL j, ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
  refine ⟨Grid.point i, ?_⟩
  rw [Finset.sum_eq_single i]
  · exact mul_ne_zero hi (Grid.diag i)
  · exact fun j _ hji => by rw [Grid.off hji, mul_zero]
  · simp

end ConnectedDS
