module

public import ConnectedDS.PendResponse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Filter
open scoped Classical
noncomputable section
namespace ConnectedDS

open PathPoly
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℝ) {t : ℝ}

@[expose] def signedBlock (A : Matrix I J ℝ) : Matrix (I ⊕ J) (I ⊕ J) ℝ :=
  fromBlocks 0 A Aᵀ 0

@[expose] def signedLevels (A : Matrix I J ℝ) := withPaths ((4 : ℝ) • signedBlock A)

@[expose] def gramPencil (G : Matrix I I ℝ) (t : ℝ) :=
  ev t Y • (1 : Matrix I I ℝ) - ev t T • G

omit [Fintype I] [Fintype J] in
theorem signed_shift (u : ℝ) :
    shift ((4 : ℝ) • signedBlock A) u =
    fromBlocks (u • (1 : Matrix I I ℝ)) ((-4 : ℝ) • A) ((-4 : ℝ) • Aᵀ)
      (u • (1 : Matrix J J ℝ)) := by
  ext (i|i) (j|j) <;> simp [shift,signedBlock,Matrix.one_apply]

omit [Fintype I] [DecidableEq I] in
theorem gram_solution {u : ℝ} (h : u ≠ 0) :
    (u • (1 : Matrix J J ℝ)) * ((-4 / u) • Aᵀ) = (-4 : ℝ) • Aᵀ := by
  rw [Matrix.smul_mul,Matrix.one_mul,smul_smul,mul_div_cancel₀ _ h]

omit [Fintype I] [DecidableEq J] in
theorem gram_complement (hu : ev t U ≠ 0) (hτ : ev t tau ≠ 0) :
    (ev t U / ev t tau) • (1 : Matrix I I ℝ) -
      ((-4 : ℝ) • A) * ((-4 / (ev t U / ev t tau)) • Aᵀ) =
    (ev t U * ev t tau)⁻¹ • gramPencil (A * Aᵀ) t := by
  have h1 : ev t U / ev t tau = (ev t U * ev t tau)⁻¹ * ev t Y := by
    rw [Y,map_pow]
    field_simp
  have h2 : -4 * (-4 / (ev t U / ev t tau)) = (ev t U * ev t tau)⁻¹ * ev t T := by
    rw [T,map_mul,map_pow,ev_C]
    push_cast
    field_simp
    ring
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,h2,h1,gramPencil,smul_sub,smul_smul,smul_smul]

theorem gram_scalars {a c : ℕ} (hle : a ≤ c) {u y z : ℝ}
    (hu : u ≠ 0) (hy : y ≠ 0) :
    ((u*y)⁻¹ ^ a * z * (u/y)^c) * y^(a+c) = z * u^(c-a) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Nat.add_sub_cancel_left]
  simp only [pow_add,mul_pow,inv_pow,div_pow]
  field_simp

end ConnectedDS
