module

public import ConnectedDS.Compression
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section
open Filter Topology Matrix
noncomputable section
namespace ConnectedDS
variable {V W K : Type} [Fintype V] [DecidableEq V]

/-- The shift remains invertible for large parameters even if its bounded
matrix part varies and merely has a finite limit. -/
theorem shift_asymptotics {X : ℝ → Matrix V V ℝ} {A : Matrix V V ℝ}
    (h : Tendsto X atTop (𝓝 A)) :
    (∀ᶠ t : ℝ in atTop, IsUnit (shift (X t) t).det) ∧
    Tendsto (fun t => (shift (X t) t)⁻¹) atTop (𝓝 0) := by
  let M := fun t : ℝ => 1 - t⁻¹ • X t
  have hm : Tendsto M atTop (𝓝 (1 : Matrix V V ℝ)) := by
    have hs := (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul h
    simpa [M] using (tendsto_const_nhds (x := (1 : Matrix V V ℝ))).sub hs
  have hd : Tendsto (fun t => (M t).det) atTop (𝓝 1) := by
    simpa [Function.comp_def] using continuous_id.matrix_det.continuousAt.tendsto.comp hm
  have hi : ContinuousAt Inv.inv (1 : Matrix V V ℝ) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv', det_one]
    exact continuousAt_inv₀ one_ne_zero
  have hinv : Tendsto (fun t => (M t)⁻¹) atTop (𝓝 (1 : Matrix V V ℝ)) := by
    simpa [Function.comp_def] using hi.tendsto.comp hm
  have he : ∀ᶠ t : ℝ in atTop, IsUnit (shift (X t) t).det ∧
      (shift (X t) t)⁻¹ = t⁻¹ • (M t)⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hd.eventually (lt_mem_nhds zero_lt_one)]
      with t ht hm'
    have hd' : IsUnit (M t).det := isUnit_iff_ne_zero.mpr (ne_of_gt hm')
    have hs : shift (X t) t = t • M t := by
      simp only [shift, M, smul_sub, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    rw [hs]
    constructor
    · rw [det_smul]
      exact (isUnit_iff_ne_zero.mpr ht.ne').pow _ |>.mul hd'
    · apply Matrix.inv_eq_left_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ht.ne',
        one_smul, Matrix.nonsing_inv_mul _ hd']
  refine ⟨he.mono fun _ ht => ht.1, ?_⟩
  have ht := (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul hinv
  rw [zero_smul] at ht
  exact ht.congr' (he.mono fun _ h' => h'.2.symm)

/-- A minimum principle. At the most negative coordinate of a column,
a nonnegative matrix with row sums below t cannot offset the shift. -/
theorem shift_nonnegative_solution {A : Matrix V V ℝ} {t : ℝ} {x : V → ℝ}
    (hn : ∀ i j, 0 ≤ A i j) (hr : ∀ i, (∑ j, A i j) < t)
    (hh : ∀ i, 0 ≤ (shift A t *ᵥ x) i) : ∀ i, 0 ≤ x i := by
  intro i
  by_contra! hi
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ x
    ⟨i, Finset.mem_univ i⟩
  have hneg := lt_of_le_of_lt (hk i (Finset.mem_univ i)) hi
  have hlt : t * x k < (A *ᵥ x) k := by
    calc
      _ < (∑ j, A k j) * x k := mul_lt_mul_of_neg_right (hr k) hneg
      _ ≤ ∑ j, A k j * x j := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_left (hk j hj) (hn _ _)
      _ = _ := rfl
  have hl := hh k
  rw [shift, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul] at hl
  exact hlt.not_ge (sub_nonneg.mp hl)

theorem shift_inv_nonneg {A : Matrix V V ℝ} {t : ℝ}
    (hn : ∀ i j, 0 ≤ A i j) (hr : ∀ i, (∑ j, A i j) < t)
    (hu : IsUnit (shift A t).det) : ∀ i j, 0 ≤ (shift A t)⁻¹ i j := by
  intro i j
  apply shift_nonnegative_solution (x := (shift A t)⁻¹.col j) hn hr _ i
  intro k
  rw [← Matrix.col_mul_eq_mulVec_col, Matrix.mul_nonsing_inv _ hu]
  change 0 ≤ (1 : Matrix V V ℝ) k j
  rw [Matrix.one_apply]
  split <;> norm_num

omit [DecidableEq V] in
theorem eventual_row_bound {X : ℝ → Matrix V V ℝ} {A : Matrix V V ℝ}
    (h : Tendsto X atTop (𝓝 A)) :
    ∀ᶠ t : ℝ in atTop, ∀ i, (∑ j, X t i j) < t := by
  apply eventually_all.mpr
  intro i
  have hr : Continuous (fun M : Matrix V V ℝ => ∑ j, M i j) :=
    continuous_finsetSum _ fun j _ => continuous_id.matrix_elem i j
  have ht := hr.continuousAt.tendsto.comp h
  filter_upwards [ht.eventually (gt_mem_nhds (lt_add_one _)),
    eventually_gt_atTop ((∑ j, A i j) + 1)] with t h1 h2
  exact lt_trans h1 h2

omit [DecidableEq V] in
theorem product_nonneg {P : Matrix W V ℝ} {Q : Matrix V K ℝ}
    (hp : ∀ i j, 0 ≤ P i j) (hq : ∀ i j, 0 ≤ Q i j) :
    ∀ i j, 0 ≤ (P * Q) i j :=
  fun i j => Finset.sum_nonneg fun k _ => mul_nonneg (hp i k) (hq k j)

theorem compression_nonneg {X : ℝ → Matrix V V ℝ} {A : Matrix V V ℝ}
    {Y : Matrix V K ℝ} (h : Tendsto X atTop (𝓝 A))
    (hx : ∀ᶠ t in atTop, ∀ i j, 0 ≤ X t i j) (hy : ∀ i j, 0 ≤ Y i j) :
    ∀ᶠ t : ℝ in atTop, ∀ i j, 0 ≤ compression (shift (X t) t) Y i j := by
  filter_upwards [hx, eventual_row_bound h, (shift_asymptotics h).1] with t hn hr hu
  exact product_nonneg (product_nonneg (fun i j => hy j i)
    (shift_inv_nonneg hn hr hu)) hy

end ConnectedDS
