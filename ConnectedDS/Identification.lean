module

public import ConnectedDS.Moments

public section
open Filter Topology Matrix
open scoped Classical
noncomputable section
namespace ConnectedDS
variable {V W K : Type} [Fintype V] [DecidableEq V]

/-- The weak real asymptotic hypotheses on the common resolvent part used in
identification. In particular we do not need a quantitative rate of decay. -/
structure VanishingKernel (H : ℝ → Matrix K K ℝ) : Prop where
  limit : Tendsto H atTop (𝓝 0)
  symm : ∀ᶠ t in atTop, (H t)ᵀ = H t
  nonneg : ∀ᶠ t in atTop, ∀ i j, 0 ≤ H t i j

namespace Marked
variable (P : Marked V K)

omit [Fintype V] [DecidableEq V] in
theorem adj_symm : P.adjᵀ = P.adj := by
  unfold adj
  rw [← Matrix.transpose_map]
  simp

omit [Fintype V] [DecidableEq V] in
theorem adj_nonneg (i j : V) : 0 ≤ P.adj i j := by
  simp only [adj, Matrix.map_apply, SimpleGraph.adjMatrix_apply]
  split <;> simp

omit [Fintype V] [DecidableEq V] in
theorem cols_nonneg (i : V) (j : K) : 0 ≤ P.cols i j := by
  simp only [cols, Matrix.map_apply, incidence, of_apply, marks]
  split <;> simp

omit [Fintype V] in
theorem shift_symm (t : ℝ) : (shift P.adj t)ᵀ = shift P.adj t := by
  simp [shift, adj_symm]

variable [Fintype K] [DecidableEq K] {H : ℝ → Matrix K K ℝ}

/-- The scalar polynomial test evaluated at a real spectral parameter. -/
@[expose] def test (P : Marked V K) (H : ℝ → Matrix K K ℝ) (t : ℝ) (s : K → ℝ) :=
  (perturbed (shift P.adj t) P.cols (H t + diagonal s)).det

omit [DecidableEq K] in
theorem regular (h : VanishingKernel H) :
    ∀ᶠ t in atTop, IsUnit (shift P.adj t).det ∧
      IsUnit (perturbed (shift P.adj t) P.cols (H t)).det ∧
      ∀ i j, 0 ≤ compression (perturbed (shift P.adj t) P.cols (H t)) P.cols i j := by
  let B := fun t => P.adj + P.cols * H t * P.colsᵀ
  have hc : Continuous (fun M : Matrix K K ℝ => P.adj + P.cols * M * P.colsᵀ) :=
    continuous_const.add ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)
  have ht : Tendsto B atTop (𝓝 P.adj) := by
    simpa [B, Function.comp_def] using hc.continuousAt.tendsto.comp h.limit
  have hn : ∀ᶠ t in atTop, ∀ i j, 0 ≤ B t i j := by
    filter_upwards [h.nonneg] with t h' i j
    exact add_nonneg (P.adj_nonneg i j)
      (product_nonneg (product_nonneg P.cols_nonneg h')
        (Q := P.colsᵀ) (fun a b => P.cols_nonneg b a) i j)
  have he : ∀ t, shift (B t) t = perturbed (shift P.adj t) P.cols (H t) :=
    fun _ => sub_add_eq_sub_sub _ _ _
  filter_upwards [(shift_asymptotics (tendsto_const_nhds (x := P.adj))).1,
    (shift_asymptotics ht).1, compression_nonneg ht hn P.cols_nonneg] with t hu hv hw
  rw [← he]
  exact ⟨hu, hv, hw⟩

/-- A fixed common part and equality of all tests for large t identify
the generating marked graph even among competitors with no generation
hypothesis. -/
theorem identify {P Q : Marked V K} (h : VanishingKernel H) (hp : P.Generating)
    (he : ∀ᶠ t in atTop, ∀ s, P.test H t s = Q.test H t s) :
    P.Same Q := by
  apply same_of_compression hp
  filter_upwards [P.regular h, Q.regular h, h.symm, he] with t hu hv hs ht
  exact compression_of_tests _ _ _ _ (H t) (P.shift_symm t) (Q.shift_symm t)
    hs hu.1 hv.1 hu.2.1 hv.2.1 hu.2.2 hv.2.2 ht

end Marked

theorem eval_spectrum (G : SimpleGraph V) (t : ℝ) :
    ((spectrum G).map (Int.castRingHom ℝ)).eval t =
      (shift ((G.adjMatrix ℤ).map (Int.castRingHom ℝ)) t).det := by
  have he : Matrix.scalar V t = t • (1 : Matrix V V ℝ) := by
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  rw [spectrum, ← Matrix.charpoly_map, Matrix.eval_charpoly, he]
  rfl

namespace Marked
variable [Fintype W] [DecidableEq W] [Fintype K]

@[expose] def DisjointMarks (Z : Marked W K) : Prop :=
  ∀ i j w, w ∈ Z.sets i → w ∈ Z.sets j → i = j

@[expose] def response (Z : Marked W K) (t : ℝ) :=
  compression (shift Z.adj t) Z.cols

theorem eval_attach (P : Marked V K) {Z : Marked W K}
    (hd : Z.DisjointMarks) {t : ℝ} (hu : IsUnit (shift Z.adj t).det) :
    ((spectrum (P.attach Z)).map (Int.castRingHom ℝ)).eval t =
      (shift Z.adj t).det * (perturbed (shift P.adj t) P.cols (Z.response t)).det := by
  rw [eval_spectrum, attach, join_matrix _ _ _ _ hd, Matrix.fromBlocks_map,
    Matrix.map_mul, Matrix.map_mul]
  exact join_det _ _ P.cols Z.cols _ hu

variable [DecidableEq K]

/-- Cancel the characteristic polynomial of the attachment before doing
any counting. -/
theorem cancel {P Q : Marked V K} {Z : Marked W K}
    {H : ℝ → Matrix K K ℝ} {z : ℝ → K → ℝ}
    (hd : Z.DisjointMarks)
    (hr : ∀ᶠ t in atTop, Z.response t = H t + diagonal (z t))
    (he : spectrum (P.attach Z) = spectrum (Q.attach Z)) :
    ∀ᶠ t in atTop, P.test H t (z t) = Q.test H t (z t) := by
  filter_upwards [hr, (shift_asymptotics (tendsto_const_nhds (x := Z.adj))).1] with t ht hu
  have h := congrArg (fun p : Polynomial ℤ => (p.map (Int.castRingHom ℝ)).eval t) he
  rw [P.eval_attach hd hu, Q.eval_attach hd hu, ht] at h
  exact mul_left_cancel₀ hu.ne_zero h

end Marked
end ConnectedDS
