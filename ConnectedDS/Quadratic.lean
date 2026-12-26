module

public import ConnectedDS.StripMirror
public import ConnectedDS.StripCross
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Filter
open scoped Classical
noncomputable section
namespace ConnectedDS

variable {V I J : Type} [Fintype V] [DecidableEq V]

/-- The resolvent pairing on a single input. -/
@[expose] def responseAt (A : Matrix V V ℝ) (x : V → ℝ) := x ⬝ᵥ (A⁻¹ *ᵥ x)

omit [DecidableEq V] in
theorem dot_column (A : Matrix V V ℝ) (X : Matrix V I ℝ) (Y : Matrix V J ℝ) (i : I) (j : J) :
    X.col i ⬝ᵥ (A *ᵥ Y.col j) = (Xᵀ * A * Y) i j := by
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  rfl

theorem response_column (A : Matrix V V ℝ) (X : Matrix V I ℝ) (i : I) :
    responseAt A (X.col i) = compression A X i i := dot_column _ _ _ _ _

theorem response_add {A : Matrix V V ℝ} (ha : Aᵀ = A) (x y : V → ℝ) :
    responseAt A (x + y) = responseAt A x + responseAt A y + 2 * (x ⬝ᵥ (A⁻¹ *ᵥ y)) := by
  have he : y ⬝ᵥ (A⁻¹ *ᵥ x) = x ⬝ᵥ (A⁻¹ *ᵥ y) := by
    rw [dotProduct_mulVec,← mulVec_transpose,transpose_nonsing_inv,ha,dotProduct_comm]
  simp only [responseAt,Matrix.mulVec_add,add_dotProduct,dotProduct_add,he]
  ring

namespace Strip
open PathPoly
variable [Fintype I] [DecidableEq I] {n : ℕ}

theorem mat_symm (S : Strip I n) (t : ℝ) : (S.mat t)ᵀ = S.mat t := by
  rw [mat,transpose_sub,transpose_smul,transpose_smul,transpose_one,S.adj_symm]

@[expose] def ends (S : Strip I n) (i j : I) :=
  (first I n).col i + S.last.col j

theorem ends_value (S : Strip I n) (h : S.Reflects) (hn : 0 < n) (i j : I) :
    ∀ᶠ t : ℝ in atTop, responseAt (S.mat t) (S.ends i j) =
      2 * (ev t S.polys.2 / ev t S.polys.1) +
        2 * (((ev t T)^(n-1) / ev t S.polys.1) * S.links i j) := by
  cases n with
  | zero => omega
  | succ n =>
    filter_upwards [S.front,h.bottom,S.cross_value] with t hf hb hc
    rw [ends,response_add (S.mat_symm t),response_column,response_column,hf.top,hb,
      dot_column,← cross,hc]
    simp [two_mul]

end Strip
end ConnectedDS
