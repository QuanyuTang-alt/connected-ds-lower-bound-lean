module

public import ConnectedDS.FullMinor
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Polynomial Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Walks
variable {I K F : Type} [Fintype I] [Field F]

@[expose] def short (A : Matrix I I ℤ) (Y : K → I → ℤ)
    (z : Fin (Fintype.card I) × K) : I → ℤ :=
  walk A Y (z.1,z.2)

theorem short_enough {A : Matrix I I ℤ} {Y : K → I → ℤ} {x : I → F}
    (h : ∀ j, liftV F (short A Y j) ⬝ᵥ x = 0) :
    ∀ j, liftV F (walk A Y j) ⬝ᵥ x = 0 := by
  rintro ⟨m,k⟩
  cases isEmpty_or_nonempty I with
  | inl hi => simp [dotProduct]
  | inr hi =>
    have hn : A.charpoly ≠ 1 := by
      intro he
      have := A.charpoly_natDegree_eq_dim
      rw [he,natDegree_one] at this
      exact Fintype.card_ne_zero this.symm
    let q := X ^ m %ₘ A.charpoly
    have hd : q.natDegree < Fintype.card I :=
      (natDegree_modByMonic_lt _ A.charpoly_monic hn).trans_eq A.charpoly_natDegree_eq_dim
    have he : liftV F (walk A Y (m,k)) =
        ∑ j ∈ range (Fintype.card I), (q.coeff j : F) • liftV F (walk A Y (j,k)) := by
      change liftV F (A^m *ᵥ Y k) = _
      rw [A.pow_eq_aeval_mod_charpoly,aeval_eq_sum_range' hd,Matrix.sum_mulVec]
      funext i
      simp only [liftV,Finset.sum_apply,Int.cast_sum,smul_mulVec,Pi.smul_apply,
        smul_eq_mul,Int.cast_mul,walk]
    rw [he,sum_dotProduct]
    apply sum_eq_zero
    intro j hj
    rw [smul_dotProduct,show liftV F (walk A Y (j,k)) ⬝ᵥ x = 0 from h (⟨j,mem_range.mp hj⟩,k),smul_zero]

theorem lift_mul (F : Type) [Field F] (A : Matrix I I ℤ) (x : I → ℤ) :
    liftV F (A *ᵥ x) = liftM F A *ᵥ liftV F x := by
  funext i
  simp [liftV,liftM,Matrix.mulVec,dotProduct]

theorem dot_step {A : Matrix I I ℤ} (hs : Aᵀ = A) (u : I → ℤ) (x : I → F) :
    liftV F u ⬝ᵥ (liftM F A *ᵥ x) = liftV F (A *ᵥ u) ⬝ᵥ x := by
  rw [dotProduct_mulVec,← mulVec_transpose,lift_mul]
  have hh : (liftM F A)ᵀ = liftM F A := congrArg (liftM F) hs
  rw [hh]

end Walks
end ConnectedDS
