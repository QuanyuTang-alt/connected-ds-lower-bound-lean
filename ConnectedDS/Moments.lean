module

public import ConnectedDS.Resolvent
public import ConnectedDS.Marked

public section
open Filter Topology Matrix
noncomputable section
namespace ConnectedDS
variable {V W K : Type} [Fintype V] [decV : DecidableEq V] [Fintype W] [DecidableEq W]

/-- Moments as matrices on the set of marks. -/
@[expose] def blockMoment (X : Matrix V V ℝ) (Y : Matrix V K ℝ) (d : ℕ) :=
  Yᵀ * X ^ d * Y

/-- Remainder after d steps of expansion of the resolvent at infinity. -/
@[expose] def remainder (X : Matrix V V ℝ) (Y : Matrix V K ℝ) (d : ℕ) (t : ℝ) :=
  Yᵀ * X ^ d * (shift X t)⁻¹ * Y

theorem remainder_limit (X : Matrix V V ℝ) (Y : Matrix V K ℝ) (d : ℕ) :
    Tendsto (remainder X Y d) atTop (𝓝 0) := by
  have hc : Continuous (fun M : Matrix V V ℝ => (Yᵀ * X^d) * M * Y) :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  unfold remainder
  simpa [Function.comp_def] using
    hc.continuousAt.tendsto.comp (shift_asymptotics (tendsto_const_nhds (x := X))).2

theorem remainder_step (X : Matrix V V ℝ) (Y : Matrix V K ℝ) (d : ℕ) :
    ∀ᶠ t : ℝ in atTop, t • remainder X Y d t = blockMoment X Y d + remainder X Y (d+1) t := by
  filter_upwards [(shift_asymptotics (tendsto_const_nhds (x := X))).1] with t ht
  have h := Matrix.mul_nonsing_inv (shift X t) ht
  unfold shift at h
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_eq_iff_eq_add] at h
  have he := congrArg (fun M => (Yᵀ * X^d) * M * Y) h
  simpa only [remainder, blockMoment, shift, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, pow_succ, Matrix.mul_assoc] using he

theorem moment_step {X : Matrix V V ℝ} {Z : Matrix W W ℝ}
    {Y : Matrix V K ℝ} {T : Matrix W K ℝ} {d : ℕ}
    (h : remainder X Y d =ᶠ[atTop] remainder Z T d) :
    blockMoment X Y d = blockMoment Z T d ∧
    remainder X Y (d+1) =ᶠ[atTop] remainder Z T (d+1) := by
  have he : ∀ᶠ t : ℝ in atTop, blockMoment X Y d + remainder X Y (d+1) t =
      blockMoment Z T d + remainder Z T (d+1) t := by
    filter_upwards [remainder_step X Y d, remainder_step Z T d, h] with t hx hz ht
    rw [← hx, ← hz, ht]
  have hl := (tendsto_const_nhds (x := blockMoment X Y d)).add (remainder_limit X Y (d+1))
  have hr := (tendsto_const_nhds (x := blockMoment Z T d)).add (remainder_limit Z T (d+1))
  have hm : blockMoment X Y d = blockMoment Z T d := by
    simpa using tendsto_nhds_unique (hl.congr' he) hr
  refine ⟨hm, ?_⟩
  filter_upwards [he] with t ht
  rw [hm] at ht
  exact add_left_cancel ht

/-- Extract all coefficients, without using a formal Laurent-series field. -/
theorem moments_of_compression {X : Matrix V V ℝ} {Z : Matrix W W ℝ}
    {Y : Matrix V K ℝ} {T : Matrix W K ℝ}
    (h : ∀ᶠ t : ℝ in atTop, compression (shift X t) Y = compression (shift Z t) T) :
    ∀ d, blockMoment X Y d = blockMoment Z T d := by
  have ht : ∀ d, remainder X Y d =ᶠ[atTop] remainder Z T d := by
    intro d
    induction d with
    | zero => simpa [Filter.EventuallyEq, remainder, compression] using h
    | succ d ih => exact (moment_step ih).2
  exact fun d => (moment_step (ht d)).1

open scoped Classical

namespace Marked
@[expose] def adj (P : Marked V K) := (P.graph.adjMatrix ℤ).map (Int.castRingHom ℝ)
@[expose] def cols (P : Marked V K) := (incidence P.sets).map (Int.castRingHom ℝ)

theorem cast_moment (P : Marked V K) (d : ℕ) (i j : K) :
    (moment (P.graph.adjMatrix ℤ) (marks P.sets) d i j : ℝ) =
      blockMoment P.adj P.cols d i j := by
  have he : moment (P.graph.adjMatrix ℤ) (marks P.sets) d i j =
      ((incidence P.sets)ᵀ * ((P.graph.adjMatrix ℤ) ^ d * incidence P.sets)) i j := by
    cases Subsingleton.elim (Classical.typeDecidableEq V) decV
    rfl
  rw [he]
  rw [blockMoment, adj, cols, Matrix.mul_assoc, ← Matrix.map_pow]
  simp only [Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.map_apply, Int.coe_castRingHom, Int.cast_sum, Int.cast_mul]

theorem same_of_compression {P Q : Marked V K} (hp : P.Generating)
    (h : ∀ᶠ t : ℝ in atTop,
      compression (shift P.adj t) P.cols = compression (shift Q.adj t) Q.cols) :
    P.Same Q := by
  apply iso_of_moments _ _ _ _ hp
  intro d i j
  apply Int.cast_injective (α := ℝ)
  rw [cast_moment, cast_moment, moments_of_compression h]

end Marked
end ConnectedDS
