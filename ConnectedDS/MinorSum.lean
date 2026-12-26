module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Polynomial
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Reader

variable {V J I : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  [Fintype I] [DecidableEq I]

section
variable {R : Type} [CommRing R]

@[expose] def part (A : Matrix V V R) (s : Finset V) :=
  A.submatrix (Subtype.val : s → V) (Subtype.val : s → V)

@[expose] def minor (A : Matrix V V R) (s : Finset V) := (part A s).det

theorem top_coeff (M : Matrix V V R) :
    (det (1 + (X : R[X]) • M.map C)).coeff (Fintype.card V) = det M := by
  rw [coeff_det_one_add_X_smul_eq_sum_minors, ← card_univ, powersetCard_self, sum_singleton]
  exact det_submatrix_equiv_self (⟨Subtype.val,fun x => ⟨x,mem_univ x⟩,fun _ => rfl,fun _ => rfl⟩ : ↥(univ : Finset V) ≃ V) M

theorem rectangular (A : Matrix V J R) (B : Matrix J V R) :
    (∑ s ∈ powersetCard (Fintype.card J) (univ : Finset V), minor (A*B) s) = det (B*A) := by
  unfold minor part
  rw [← coeff_det_one_add_X_smul_eq_sum_minors, ← top_coeff (B*A),Matrix.map_mul,Matrix.map_mul,
    ← Matrix.smul_mul,det_one_add_mul_comm,Matrix.mul_smul]

theorem minor_scale (d : V → R) (M : Matrix V V R) (s : Finset V) :
    minor (diagonal d * M) s = (∏ i ∈ s, d i) * minor M s := by
  have hh : part (diagonal d * M) s =
      diagonal (fun i : s => d i.val) * part M s := by
    ext i j
    simp only [part,submatrix_apply,diagonal_mul]
  unfold minor
  rw [hh,det_mul,det_diagonal,prod_subtype s (p := fun i => i ∈ s) (fun i => Iff.rfl)]

theorem weighted (F : Matrix V J R) (d : V → R) :
    (∑ s ∈ powersetCard (Fintype.card J) (univ : Finset V),
        (∏ i ∈ s, d i) * minor (F*Fᵀ) s) = det (Fᵀ * (diagonal d * F)) := by
  simp_rw [← minor_scale, ← Matrix.mul_assoc (diagonal d) F Fᵀ]
  exact rectangular (diagonal d * F) Fᵀ

end

end Reader
end ConnectedDS
