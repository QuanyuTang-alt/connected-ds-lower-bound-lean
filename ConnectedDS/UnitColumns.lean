module

public import ConnectedDS.Discriminant
public import ConnectedDS.TinyForm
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

theorem lift_column (hn : A.det ≠ 0) (he : ∀ i, Even (x i)) (z : ZMod (modulus A)) :
    ∃ y, Short A y ∧ (∀ i, Even (y i)) ∧
      ∀ u, (pairing A u y : ZMod (modulus A)) = z * (pairing A u x : ℤ) := by
  obtain ⟨m,rfl⟩ := ZMod.intCast_surjective z
  obtain ⟨w,hw⟩ := shorten hn (m • x)
  refine ⟨_,hw,even_corrected (v := m • x) (fun i => (he i).mul_left m) w,fun u => ?_⟩
  rw [pairing,mulVec_add,mulVec_smul,mulVec_smul,undo_right,dotProduct_add,
    dotProduct_smul,dotProduct_smul,dotProduct_smul]
  simp [pairing,-modulus_eq]

theorem pairing_mat {J : Type} (Z : Matrix I J ℤ) (i j : J) :
    (Zᵀ * cof A * Z) i j = pairing A (Z.col i) (Z.col j) := by
  rw [Matrix.mul_assoc]
  rfl

theorem lift_two (hn : A.det ≠ 0) (hs : Aᵀ = A) (he : ∀ i, Even (x i))
    {H : Tiny} {z} (ht : Target (modulus A) (pairing A x x) H z) :
    ∃ Z : Matrix I (Fin 2) ℤ, (∀ j, Short A (Z.col j)) ∧ reduceM 2 Z = 0 ∧
      ∀ i j, (modulus A : ℤ) ∣ (Zᵀ * cof A * Z + H) i j := by
  choose y hy hy' hm using fun j => lift_column hn he (z j)
  let Z := Matrix.of fun i j => y j i
  refine ⟨Z,hy,?_,fun i j => ?_⟩
  · ext i j
    exact (hy' j i).intCast_zmod_two
  · rw [Matrix.add_apply,pairing_mat,← ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.cast_add,ht.congr]
    change (pairing A (y i) (y j) : ZMod (modulus A)) + _ = _
    rw [hm j,pairing_swap hs (y i) x,hm i]
    ring

end Border
end ConnectedDS
