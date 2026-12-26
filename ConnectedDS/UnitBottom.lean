module

public import ConnectedDS.UnitColumns
import Mathlib.Tactic.Choose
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
  {Z : Matrix I (Fin 2) ℤ} {H D : Tiny} {u : ℤ} {z : Fin 2 → ZMod (modulus A)}

theorem bottom_exists (hd : ∀ i j, (modulus A : ℤ) ∣ (Zᵀ * cof A * Z + H) i j) :
    ∃ D : Tiny, (modulus A : ℤ) • D = Zᵀ * cof A * Z + H := by
  choose a ha using hd
  exact ⟨Matrix.of a,Matrix.ext (fun i j => (ha i j).symm)⟩

theorem bottom_symm (hn : A.det ≠ 0) (hs : Aᵀ = A) (ht : Hᵀ = H)
    (he : (modulus A : ℤ) • D = Zᵀ * cof A * Z + H) : Dᵀ = D := by
  have hp : (modulus A : ℤ) ≠ 0 := by simpa using hn
  have h := congrArg Matrix.transpose he
  rw [transpose_smul,transpose_add,transpose_mul,transpose_mul,transpose_transpose,
    cof_symm A hs,ht,← Matrix.mul_assoc,← he] at h
  exact Matrix.ext fun i j => mul_left_cancel₀ hp (congrArg (fun T => T i j) h)

theorem bottom_parity (ho : Odd (modulus A)) (hz : reduceM 2 Z = 0) (ht : reduceM 2 H = 1)
    (he : (modulus A : ℤ) • D = Zᵀ * cof A * Z + H) : reduceM 2 D = 1 := by
  have hh : reduceM 2 ((modulus A : ℤ) • D) = reduceM 2 D := by
    ext i j
    change (((modulus A : ℤ) • D) i j : ZMod 2) = (D i j : ZMod 2)
    rw [Matrix.smul_apply,smul_eq_mul,Int.cast_mul,Int.cast_natCast,ho.natCast_zmod_two,one_mul]
  rw [← hh,he]
  unfold reduceM at hz ht ⊢
  rw [Matrix.map_add,Matrix.map_mul,hz,Matrix.mul_zero,zero_add,ht]
  exact map_add _

theorem bottom_bound {b : ℕ} (hn : A.det ≠ 0) (hA : Bounded A b)
    (hz : ∀ j, Short A (Z.col j)) (ht : Bounded H (8*modulus A))
    (he : (modulus A : ℤ) • D = Zᵀ * cof A * Z + H) :
    Bounded D (Fintype.card I*(Fintype.card I*b)+8) := by
  intro i j
  have hp : 0 < (modulus A : ℤ) := by rw [modulus_eq];exact abs_pos.mpr hn
  apply le_of_mul_le_mul_right _ hp
  rw [mul_comm,← abs_of_pos hp,← abs_mul,← smul_eq_mul,← Matrix.smul_apply,he,
    Matrix.add_apply,pairing_mat]
  refine (abs_add_le _ _).trans ?_
  have h₁ := dot_le ((hz i).bound hn hA) (hz j)
  have h₂ := ht i j
  rw [Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul,add_mul,abs_of_pos hp]
  rw [Nat.cast_mul,Nat.cast_ofNat] at h₂
  exact add_le_add h₁ h₂

theorem unit_grow (hn : A.det ≠ 0) (ht : |H.det| = modulus A)
    (he : (modulus A : ℤ) • D = Zᵀ * cof A * Z + H) : |(grow A Z D).det| = 1 := by
  have h := det_grow A Z D
  rw [he,add_sub_cancel_left,Fintype.card_fin] at h
  have hp : 0 < (modulus A : ℤ) := by rw [modulus_eq];exact abs_pos.mpr hn
  apply mul_right_cancel₀ (pow_ne_zero 2 hp.ne')
  rw [← abs_of_pos (pow_pos hp 2),← abs_mul,h,abs_mul,ht,abs_of_pos (pow_pos hp 2),
    ← modulus_eq,one_mul,sq]

end Border
end ConnectedDS
