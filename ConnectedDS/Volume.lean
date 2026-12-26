module

public import ConnectedDS.Inclusion
public import ConnectedDS.MinorBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Reader

set_option linter.unusedSectionVars false

variable {V J I : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  [Fintype I] [DecidableEq I]

@[expose] def gram (F : Matrix V J ℝ) := F * Fᵀ

/-- An integral matrix on a real subspace described by an orthonormal frame.
The covolume parameter is the absolute pseudodeterminant. -/
structure Support (M : Matrix V V ℝ) (F : Matrix V J ℝ) (Z : ℝ) : Prop where
  orth : Fᵀ * F = 1
  factor : ∃ D : Matrix J J ℝ, M = F * D * Fᵀ ∧ |D.det| = Z
  pos : 0 < Z
  integer : ∃ A : Matrix V V ℤ, M = A.map (Int.castRingHom ℝ)

variable {F : Matrix V J ℝ} {M : Matrix V V ℝ} {Z : ℝ}

theorem part_square (L : Matrix V J ℝ) (D : Matrix J J ℝ)
    {b : Finset V} (e : ↥b ≃ J) :
    minor (L * D * Lᵀ) b = (L.submatrix (Subtype.val : b → V) e).det ^ 2 * D.det := by
  let E := L.submatrix (Subtype.val : b → V) e
  have he : part (L*D*Lᵀ) b = E * D.submatrix e e * Eᵀ := by
    rw [part,submatrix_mul _ _ _ e _ e.bijective,submatrix_mul _ _ _ e _ e.bijective]
    rfl
  rw [minor,he,det_mul,det_mul,det_transpose,det_submatrix_equiv_self]
  dsimp [E];ring

theorem part_gram (L : Matrix V J ℝ) {b : Finset V} (e : ↥b ≃ J) :
    minor (gram L) b = (L.submatrix (Subtype.val : b → V) e).det ^ 2 := by
  simpa [gram] using part_square L 1 e

theorem Support.volume (h : Support M F Z) {b : Finset V} (hb : b.card = Fintype.card J) :
    |minor M b| = Z * minor (gram F) b := by
  obtain ⟨D,hM,hZ⟩ := h.factor
  let e : b ≃ J := Fintype.equivOfCardEq (by simpa using hb)
  rw [hM,part_square F D e,part_gram F e,abs_mul,hZ,abs_of_nonneg (sq_nonneg _),mul_comm]

theorem Support.integral (h : Support M F Z) {b : Finset V} (hb : b.card = Fintype.card J) :
    ∃ n : ℕ, Z * minor (gram F) b = (n : ℝ) := by
  rw [← h.volume hb]
  obtain ⟨A,ha⟩ := h.integer
  refine ⟨(minor A b).natAbs,?_⟩
  have he : minor M b = Int.castRingHom ℝ (minor A b) := by
    rw [ha,minor,minor,RingHom.map_det];rfl
  rw [he]
  simp

theorem Support.lower (h : Support M F Z) {b : Finset V} (hb : b.card = Fintype.card J)
    (hp : 0 < minor (gram F) b) : 1 ≤ Z * minor (gram F) b := by
  obtain ⟨n,hn⟩ := h.integral hb
  have hn' := mul_pos h.pos hp
  rw [hn] at hn' ⊢
  exact_mod_cast Nat.succ_le_of_lt (show 0 < n by exact_mod_cast hn')

end Reader
end ConnectedDS
