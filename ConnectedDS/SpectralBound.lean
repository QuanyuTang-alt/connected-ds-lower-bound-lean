module

public import ConnectedDS.SpectralRank
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Module Polynomial
open scoped Classical
noncomputable section
namespace ConnectedDS

variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] {A : Matrix I I ℝ} {B : Matrix J J ℝ}

/-- Geometric multiplicity of a real symmetric matrix. -/
theorem mult_ker (h : A.IsHermitian) (t : ℝ) :
    A.charpoly.rootMultiplicity t = finrank ℝ (LinearMap.ker (shift A t).mulVecLin) := by
  have hh := (shift A t).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,Module.finrank_pi] at hh
  have := rank_plus_mult h t
  omega

/-- After imposing K linear constraints the first eigenspace maps
injectively into the second. -/
theorem mult_bound (ha : A.IsHermitian) (hb : B.IsHermitian) (t : ℝ)
    (L : (I → ℝ) →ₗ[ℝ] (K → ℝ)) (R : (I → ℝ) →ₗ[ℝ] (J → ℝ))
    (h : ∀ x, (shift A t) *ᵥ x = 0 → L x = 0 →
      (shift B t) *ᵥ R x = 0 ∧ (R x = 0 → x = 0)) :
    A.charpoly.rootMultiplicity t ≤ B.charpoly.rootMultiplicity t + Fintype.card K := by
  rw [mult_ker ha,mult_ker hb]
  let E := LinearMap.ker (shift A t).mulVecLin
  let F := LinearMap.ker (shift B t).mulVecLin
  let M := L.comp E.subtype
  let T := E.subtype.comp (LinearMap.ker M).subtype
  have hh (x : LinearMap.ker M) := h (T x) x.val.property x.property
  let S : (LinearMap.ker M) →ₗ[ℝ] F :=
    (R.comp T).codRestrict F (fun x => (hh x).1)
  have hi : Function.Injective S := by
    intro x y hxy
    have he : R (T x) = R (T y) := congrArg Subtype.val hxy
    have hx : R (T (x-y)) = 0 := by
      change R (T x - T y) = 0
      rw [map_sub,he,sub_self]
    exact sub_eq_zero.mp (Subtype.ext (Subtype.ext ((hh (x-y)).2 hx)))
  have h1 := LinearMap.finrank_le_finrank_of_injective hi
  have h3 := M.finrank_range_add_finrank_ker
  have h4 : finrank ℝ (LinearMap.range M) ≤ Fintype.card K := by
    simpa using (LinearMap.range M).finrank_le
  change finrank ℝ E ≤ finrank ℝ F + _
  omega

end ConnectedDS
