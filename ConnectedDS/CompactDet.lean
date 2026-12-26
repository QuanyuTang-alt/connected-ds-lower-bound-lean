module

public import ConnectedDS.Compact
public import ConnectedDS.Pendant
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Real
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Reader

namespace Compact

set_option linter.unusedSectionVars false

variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
    {M N : Matrix V V ℝ} {F : Matrix V J ℝ} {D E : Matrix J J ℝ}

theorem transport (S : Switch M N)
    (hm : M = F * D * Fᵀ) (hn : N = F * E * Fᵀ) (ho : Fᵀ * F = 1) :
    S.O * F * D = F * E * (Fᵀ * S.O * F) := by
  have hh := congrArg (· * F) S.act.symm
  simp only [hm,hn] at hh
  simpa only [Matrix.mul_assoc,ho,Matrix.mul_one] using hh

theorem transport_det (S : Switch M N)
    (hm : M = F * D * Fᵀ) (hn : N = F * E * Fᵀ) (ho : Fᵀ * F = 1)
    (hd : D.det ≠ 0) (c : ℝ) :
    (c • (1 : Matrix J J ℝ) - D).det = (c • (1 : Matrix J J ℝ) - E).det := by
  let G := Fᵀ * S.O * F
  have ht : S.O * F * D = F * E * G := transport S hm hn ho
  have hleft : G * D = E * G := by
    calc
      _ = Fᵀ * (S.O * F * D) := by simp only [G, Matrix.mul_assoc]
      _ = _ := by rw [ht,← Matrix.mul_assoc Fᵀ (F*E),← Matrix.mul_assoc Fᵀ F,ho,Matrix.one_mul]
  have hh : (Fᵀ * S.Oᵀ) * (S.O * F * D) = D := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc Fᵀ,S.orth,Matrix.mul_one,
      ho,Matrix.one_mul]
  rw [ht,← Matrix.mul_assoc] at hh
  have hd' := congrArg Matrix.det hh
  rw [det_mul] at hd'
  have hg : G.det ≠ 0 :=
    by intro hg;rw [hg,mul_zero] at hd';exact hd hd'.symm
  have eq : G * (c • (1 : Matrix J J ℝ) - D) = (c • (1 : Matrix J J ℝ) - E) * G := by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.one_mul,Matrix.mul_one,hleft]
  exact mul_left_cancel₀ hg (by rw [← det_mul,eq,det_mul,mul_comm])

variable {U H : Type} [Fintype U] [DecidableEq U] [Fintype H] [DecidableEq H]
    {p : H → ℕ} {c : ℝ}

@[expose] def horizontal (A : Matrix U H ℝ) (p : H → ℕ) (c : ℝ) :=
  (A * roots p) * (diagonal (fun i => (c - p i)⁻¹) * (roots p * Aᵀ))

theorem eliminate (B : Matrix U U ℝ) (A : Matrix U H ℝ)
    (hc : ∀ i, c ≠ p i) :
    (c • (1 : Matrix (U ⊕ H) (U ⊕ H) ℝ) - reduced p B A).det =
      (c • (1 : Matrix U U ℝ) - B - horizontal A p c).det * ∏ i, (c-p i) := by
  let D : Matrix H H ℝ := diagonal fun i => c - p i
  let E : Matrix H H ℝ := diagonal fun i => (c - p i)⁻¹
  have hi : D * E = 1 := by
    unfold D E
    rw [diagonal_mul_diagonal,← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (sub_ne_zero.mpr (hc i))
  have he : c • (1 : Matrix (U ⊕ H) (U ⊕ H) ℝ) - reduced p B A =
      fromBlocks (c • (1 : Matrix U U ℝ)-B) (-(A * roots p)) (-(roots p * Aᵀ)) D := by
    ext (i|i) (j|j) <;> simp [reduced,D,sizes,Matrix.one_apply,diagonal_apply]
    split <;> simp
  have hh : D * (-(E * (roots p * Aᵀ))) = -(roots p * Aᵀ) := by
    rw [Matrix.mul_neg,← Matrix.mul_assoc,hi,Matrix.one_mul]
  rw [he,det_eliminate _ _ _ _ _ hh,Matrix.neg_mul,Matrix.mul_neg,neg_neg,show D = diagonal (fun i => c-p i) from rfl,det_diagonal]
  rfl

end Compact

end Reader
end ConnectedDS
