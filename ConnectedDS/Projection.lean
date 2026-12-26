module

public import ConnectedDS.KernelOperations

public section
open Filter Topology Matrix
open scoped Classical
noncomputable section
namespace ConnectedDS
variable {W K : Type} [Fintype W] [DecidableEq W]

theorem compression_limit (X : Matrix W W ℝ) (Y : Matrix W K ℝ) :
    Tendsto (fun t => compression (shift X t) Y) atTop (𝓝 0) := by
  have he : (fun t => compression (shift X t) Y) = remainder X Y 0 := by
    funext t
    simp [remainder, compression]
  rw [he]
  exact remainder_limit _ _ _

theorem leading_compression (X : Matrix W W ℝ) (Y : Matrix W K ℝ) :
    Tendsto (fun t => t • compression (shift X t) Y) atTop (𝓝 (Yᵀ * Y)) := by
  have he := (tendsto_const_nhds (x := blockMoment X Y 0)).add (remainder_limit X Y 1)
  have hv : Tendsto (fun t => t • remainder X Y 0 t) atTop (𝓝 (blockMoment X Y 0 + 0)) :=
    he.congr' ((remainder_step X Y 0).mono fun _ h => h.symm)
  simpa [remainder, blockMoment, compression] using hv

/-- For arbitrary real columns, the diagonal quadratic forms are
eventually nonnegative. A zero column is dealt with separately. -/
theorem compression_diag (X : Matrix W W ℝ) (Y : Matrix W K ℝ) (i : K) :
    ∀ᶠ t in atTop, 0 ≤ compression (shift X t) Y i i := by
  by_cases hi : ∀ j, Y j i = 0
  · exact Eventually.of_forall fun t => by simp [compression, Matrix.mul_apply, hi]
  push Not at hi
  obtain ⟨j, hj⟩ := hi
  have hp : 0 < (Yᵀ * Y) i i := by
    exact Finset.sum_pos' (fun k _ => mul_self_nonneg (Y k i))
      ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩
  have hc : Continuous (fun M : Matrix K K ℝ => M i i) := continuous_id.matrix_elem i i
  have ht := hc.continuousAt.tendsto.comp (leading_compression X Y)
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually (lt_mem_nhds hp)] with t hp' ht'
  exact (pos_of_mul_pos_right ht' hp'.le).le

namespace Marked
variable [Fintype K] [DecidableEq K]

/-- The projected columns may have either sign. Off the diagonal their
response agrees with the nonnegative response of the full graph. -/
@[expose] def Projects (P : Marked W K) (z : Substitution K) : Prop :=
  ∃ Y : Matrix W K ℝ, ∀ᶠ t in atTop,
    P.response t = compression (shift P.adj t) Y + diagonal (z.value t)

theorem Projects.vanishing {P : Marked W K} {z : Substitution K}
    (h : P.Projects z) : VanishingKernel (P.common z).value := by
  obtain ⟨Y, hy⟩ := h
  have he : ∀ᶠ t in atTop, (P.common z).value t = compression (shift P.adj t) Y := by
    filter_upwards [P.common_value z, hy] with t ht he
    rw [ht, he, add_sub_cancel_right]
  refine ⟨(compression_limit P.adj Y).congr' (he.mono fun _ h => h.symm), ?_, ?_⟩
  · filter_upwards [he] with t ht
    rw [ht]
    exact compression_symm _ _ (P.shift_symm t)
  · have hn : ∀ᶠ t in atTop, ∀ i j, 0 ≤ P.response t i j :=
      compression_nonneg (tendsto_const_nhds (x := P.adj))
        (Eventually.of_forall fun _ => P.adj_nonneg) P.cols_nonneg
    have hd : ∀ᶠ t in atTop, ∀ i, 0 ≤ compression (shift P.adj t) Y i i :=
      eventually_all.mpr (compression_diag P.adj Y)
    filter_upwards [he, hd, hn, P.common_value z] with t ht hdiag hpos hv i j
    by_cases hij : i = j
    · rw [ht, hij]
      exact hdiag _
    · rw [hv, Matrix.sub_apply, diagonal_apply_ne _ hij, sub_zero]
      exact hpos i j

end Marked
end ConnectedDS
