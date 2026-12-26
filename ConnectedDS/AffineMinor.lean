module

public import ConnectedDS.AffineLift
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.BigOperators

public section
open Polynomial Matrix
noncomputable section
namespace ConnectedDS
variable {ι J E : Type} [Fintype ι] [DecidableEq ι] [Fintype J]

theorem poly_det_degree {R : Type} [CommRing R] {d : ℕ} {A : Matrix ι ι R[X]}
    (h : ∀ i j, (A i j).natDegree ≤ d) :
    A.det.natDegree ≤ Fintype.card ι * d := by
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  exact (Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => h (σ j) j)).trans_eq (by simp)

namespace Affine
variable (p : ℕ) [Fact p.Prime]

/-- Lift a full-row-rank modular evaluation to a nonzero polynomial
minor. A right inverse handles rectangular matrices and avoids a
choice of pivot columns. -/
theorem minor (x : ι → E ⊕ E → ℤ) (w : J → List (E ⊕ E))
    {d : ℕ} (hw : ∀ j, (w j).length ≤ d)
    (hi : LinearIndependent (ZMod p) (fun i j => ((word (w j) (x i) : ℤ) : ZMod p))) :
    ∃ M : Matrix ι ι ℤ[X], M.det ≠ 0 ∧
      M.det.natDegree ≤ Fintype.card ι * (d * (p+1)) ∧
      ∀ φ : ℤ[X] →+* ℚ, ∀ i i', (∀ k, φ (line (x i) k) = φ (line (x i') k)) →
        (M.map φ) i = (M.map φ) i' := by
  let A := Matrix.of fun i j => ((word (w j) (x i) : ℤ) : ZMod p)
  obtain ⟨B,hB⟩ := row_right_inverse A hi
  let L := Matrix.of fun i j => liftWord p d (w j) (x i)
  let T := Matrix.of fun j i => C ((B j i).val : ℤ)
  let δ := (X ^ p - X : (ZMod p)[X]) ^ d
  have hr : L.map (red p) = δ • A.map C := by
    apply Matrix.ext
    intro i j
    exact red_liftWord p (hw j) (x i)
  have ht : T.map (red p) = B.map C := by
    apply Matrix.ext
    intro j i
    change (C ((B j i).val : ℤ)).map (Int.castRingHom (ZMod p)) = C (B j i)
    rw [Polynomial.map_C, Int.coe_castRingHom, Int.cast_natCast, ZMod.natCast_zmod_val]
  refine ⟨L * T, ?_, ?_, ?_⟩
  · intro he
    have hh := congrArg (red p) he
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, hr, ht, Matrix.smul_mul,
      ← Matrix.map_mul, hB, Matrix.map_one, det_smul, det_one, mul_one, map_zero] at hh
    all_goals try simp
    exact (pow_ne_zero _ (pow_ne_zero _ (X_pow_sub_X_ne_zero (Fact.out : Nat.Prime p).one_lt))) hh
  · apply poly_det_degree
    intro i j
    rw [Matrix.mul_apply]
    apply natDegree_sum_le_of_forall_le
    intro k _
    apply natDegree_mul_le.trans
    have hz : (T k j).natDegree = 0 := natDegree_C ((B k j).val : ℤ)
    rw [hz, Nat.add_zero]
    exact liftWord_degree p (hw k) (x i)
  · intro φ i i' he
    rw [Matrix.map_mul]
    funext j
    simp only [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg (· * _) (liftWord_eq p φ d (w k) he)

end Affine
end ConnectedDS
