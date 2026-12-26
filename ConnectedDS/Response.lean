module

public import ConnectedDS.ListHeight
import Mathlib.Tactic.Positivity

public section
open Filter Matrix Polynomial
open scoped Classical
noncomputable section
namespace ConnectedDS
variable {V K : Type} [Fintype V] [DecidableEq V]

/-- Uniform entry bounds including a common denominator. -/
structure KernelData.Bound (H : KernelData K) (d : ℕ) (b : ℝ) : Prop where
  den : Fits H.den d b
  num : ∀ i j, Fits (H.num i j) d b

structure Substitution.Bound (z : Substitution K) (d : ℕ) (b : ℝ) : Prop where
  den : ∀ i, Fits (z.den i) d b
  num : ∀ i, Fits (z.num i) d b

theorem Fits.det_uniform {A : Matrix V V ℤ[X]} {d : ℕ} {b : ℝ}
    (h : ∀ i j, Fits (A i j) d b) :
    Fits A.det (Fintype.card V * d)
      ((Nat.factorial (Fintype.card V) : ℝ) * b ^ Fintype.card V) := by
  simpa using (Fits.det (D := fun _ => d) (B := fun _ => b) h)

theorem Fits.adjugate_uniform {A : Matrix V V ℤ[X]} {d : ℕ} {b : ℝ}
    (h : ∀ i j, Fits (A i j) d b) (hb : 1 ≤ b) (i j : V) :
    Fits (A.adjugate i j) (Fintype.card V * d)
      ((Nat.factorial (Fintype.card V) : ℝ) * b ^ Fintype.card V) := by
  rw [Matrix.adjugate_apply]
  apply Fits.det_uniform
  intro k l
  by_cases hk : k = j
  · subst k
    rw [Matrix.updateRow_self, Pi.single_apply]
    split
    · exact ⟨by simp, by simpa⟩
    · exact Fits.zero (zero_le_one.trans hb)
  · rw [Matrix.updateRow_ne hk]
    exact h k l

namespace Marked
variable (P : Marked V K)

@[expose] def polyShift :=
  (X : ℤ[X]) • (1 : Matrix V V ℤ[X]) - (P.graph.adjMatrix ℤ).map C

omit [Fintype V] in
theorem eval_polyShift (t : ℝ) :
    P.polyShift.map (ev t) = shift P.adj t := by
  ext i j
  simp [polyShift, shift, adj, Matrix.one_apply, apply_ite (ev t)]

theorem polyShift_det_ne : P.polyShift.det ≠ 0 := by
  obtain ⟨t, ht⟩ := (shift_asymptotics (tendsto_const_nhds (x := P.adj))).1.exists
  intro h
  have he := congrArg (ev t) h
  rw [RingHom.map_det, RingHom.mapMatrix_apply, P.eval_polyShift, map_zero] at he
  exact ht.ne_zero he

/-- A cleared polynomial representation of the matrix of resolvent
pairings for every graph, not only for the selected attachment. -/
@[expose] def responseKernel : KernelData K where
  den := P.polyShift.det
  num := ((incidence P.sets).map C)ᵀ * P.polyShift.adjugate * ((incidence P.sets).map C)
  nz := P.polyShift_det_ne

theorem responseKernel_value (t : ℝ) :
    P.responseKernel.value t = P.response t := by
  have hy : ((incidence P.sets).map C).map (ev t) = P.cols := by
    ext i j
    simp [cols]
  have hyt : (((incidence P.sets).map C)ᵀ).map (ev t) = P.colsᵀ :=
    congrArg Matrix.transpose hy
  have ha : P.polyShift.adjugate.map (ev t) = (shift P.adj t).adjugate := by
    rw [← P.eval_polyShift]
    exact (ev t).map_adjugate _
  simp only [KernelData.value, responseKernel, RingHom.map_det, RingHom.mapMatrix_apply,
    eval_polyShift, Matrix.map_mul, hyt, hy, ha, response, compression,
    Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.smul_mul]

theorem responseKernel_bound :
    P.responseKernel.Bound (Fintype.card V)
      (((Fintype.card V : ℝ) + 1) ^ 2 *
        ((Nat.factorial (Fintype.card V) : ℝ) * 2 ^ Fintype.card V)) := by
  let n := Fintype.card V
  let b := (Nat.factorial n : ℝ) * 2 ^ n
  have hb : 0 ≤ b := by unfold b; positivity
  have hp : ∀ i j, Fits (P.polyShift i j) 1 2 := charmatrix_fits _
  have ha : ∀ i j, Fits (P.polyShift.adjugate i j) n b := by
    intro i j
    simpa [n, b] using Fits.adjugate_uniform hp (by norm_num) i j
  have hc : Fits P.polyShift.det n b := by simpa [n, b] using Fits.det_uniform hp
  let Y := (incidence P.sets).map C
  have hy : ∀ i j, Fits (Y i j) 0 1 := incidence_fits _
  have h1 : ∀ i j, Fits ((Yᵀ * P.polyShift.adjugate) i j) n (n * b) := by
    intro i j
    rw [Matrix.mul_apply]
    change Fits _ n (((Finset.univ : Finset V).card : ℝ) * b)
    apply Fits.sum
    intro k _
    simpa using (hy k i).mul (ha k j)
  constructor
  · apply hc.mono le_rfl
    change b ≤ ((n : ℝ) + 1) ^ 2 * b
    exact le_mul_of_one_le_left hb (one_le_pow₀ (by simp))
  · intro i j
    have h2 : Fits ((Yᵀ * P.polyShift.adjugate * Y) i j) n (n * (n * b)) := by
      rw [Matrix.mul_apply]
      change Fits _ n (((Finset.univ : Finset V).card : ℝ) * (n * b))
      apply Fits.sum
      intro k _
      simpa using (h1 i k).mul (hy k j)
    apply h2.mono le_rfl
    rw [← mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_right
      zero_le_one) _) hb

end Marked
end ConnectedDS
