module

public import ConnectedDS.Identification
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

variable {I J V K : Type} [Fintype V]

@[expose] def elevate (x : V → ℤ) : V → ℝ := fun i => x i

omit [Fintype V] in
theorem elevate_mix (w : I → V → ℤ) (s : Finset I) (c : I → ℤ) :
    elevate (mix w s c) = ∑ i ∈ s, (c i : ℝ) • elevate (w i) := by
  funext v
  simp [elevate,mix,Finset.sum_apply]

theorem elevate_mul (A : Matrix V V ℤ) (x : V → ℤ) :
    elevate (A *ᵥ x) = (A.map (Int.castRingHom ℝ)) *ᵥ (elevate x) := by
  funext v
  simp [elevate,Matrix.mulVec,dotProduct]

theorem Generates.detect {w : I → V → ℤ} (h : Generates w) {x : V → ℝ}
    (hx : ∀ i, x ⬝ᵥ elevate (w i) = 0) : x = 0 := by
  funext v
  obtain ⟨s,c,hc⟩ := h v
  have he : elevate (mix w s c) = Pi.single v 1 := by
    rw [hc]
    funext i
    simp [elevate,Pi.single_apply]
  have hh := congrArg (fun y => x ⬝ᵥ y) he
  simpa [elevate_mix,dotProduct_sum,dotProduct_smul,hx] using hh.symm

namespace Marked
variable {P : Marked V K} {t : ℝ} {x : V → ℝ}

theorem generating_eigen (hg : P.Generating) (hx : P.adj *ᵥ x = t • x)
    (hy : P.colsᵀ *ᵥ x = 0) : x = 0 := by
  apply Generates.detect hg
  rintro ⟨n,k⟩
  induction n with
  | zero =>
    simp only [walk,pow_zero,one_mulVec]
    rw [dotProduct_comm]
    exact congrFun hy k
  | succ n ih =>
    rw [walk_succ _ _ (n,k),elevate_mul,dotProduct_mulVec,
      ← mulVec_transpose]
    change P.adjᵀ *ᵥ x ⬝ᵥ _ = _
    rw [P.adj_symm,hx,smul_dotProduct,ih,smul_zero]

end Marked
end ConnectedDS
