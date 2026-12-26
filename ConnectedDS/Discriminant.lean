module

public import ConnectedDS.GoodBorder
public import ConnectedDS.FormExists
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Border
variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℤ} {x : I → ℤ}

@[expose] def pairing (A : Matrix I I ℤ) (x y : I → ℤ) := x ⬝ᵥ (cof A *ᵥ y)

theorem pairing_swap (hs : Aᵀ = A) (x y : I → ℤ) : pairing A x y = pairing A y x := by
  rw [pairing,pairing,dotProduct_mulVec,← mulVec_transpose,cof_symm _ hs,dotProduct_comm]

theorem pairing_modulus (hn : A.det ≠ 0) (x : I → ℤ) :
    modulus (oneMore A x 0) = (pairing A x x).natAbs := by
  have h := det_grow A (replicateCol Unit x) (0 : Matrix Unit Unit ℤ)
  rw [Fintype.card_unit,pow_one,smul_zero,zero_sub] at h
  conv_rhs at h => rhs; rw [Matrix.det_unique,Matrix.neg_apply,
    Matrix.mul_assoc,Matrix.mul_apply]
  change (oneMore A x 0).det * (modulus A : ℤ) = A.det * -(pairing A x x) at h
  have he := congrArg abs h
  rw [abs_mul,abs_mul,abs_neg,modulus_eq,abs_abs,mul_comm |A.det|] at he
  have he' := mul_right_cancel₀ (abs_pos.mpr hn).ne' he
  apply Int.ofNat_injective
  change ((modulus (oneMore A x 0) : ℕ) : ℤ) = ((pairing A x x).natAbs : ℤ)
  rw [modulus_eq,Int.natCast_natAbs,he']

theorem Good.pairing_unit (hx : Good A x) (hs : Aᵀ = A) (hn : A.det ≠ 0)
    (hm : MaxNull A 1) : IsUnit ((pairing A x x : ℤ) : ZMod (modulus A)) := by
  have hc : (pairing A x x).natAbs.Coprime (modulus A) := by
    rw [← pairing_modulus hn]
    apply Nat.coprime_of_dvd
    intro p hp hz hd
    let _ : Fact p.Prime := ⟨hp⟩
    have h1 := hx.drop hs p hd 0
    have h2 := hm p
    have h3 : nullity (reduceM p (oneMore A x 0)) = 0 := by omega
    exact null_det.mp h3 ((reduce_singular p).mpr hz)
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr hc
  rw [← Int.cast_natCast,Int.natCast_natAbs] at hu
  rcases abs_choice (pairing A x x) with h | h <;> rw [h] at hu
  · exact hu
  · simpa using hu.neg

end Border
end ConnectedDS
