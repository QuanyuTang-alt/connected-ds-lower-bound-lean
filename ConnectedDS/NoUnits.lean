module

public import ConnectedDS.PolyRank
public import ConnectedDS.BlindRank
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Module Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Input
open Walks Border
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F]
  {A : Matrix I I ℤ} {x : I → F} {t : F}

theorem sign_null (ha : Units A) (s : ℤ) (hs : s*s = 1) :
    nullity (Walks.liftM F (signed s A)) = 0 := by
  rw [null_det]
  have hh := ha s hs
  have hd : (signed s A).det = 1 ∨ (signed s A).det = -1 := by
    rcases le_total 0 (signed s A).det with hp|hp
    · exact Or.inl (by rwa [abs_of_nonneg hp] at hh)
    · rw [abs_of_nonpos hp] at hh;omega
  have he : (Walks.liftM F (signed s A)).det = ((signed s A).det : F) :=
    ((Int.castRingHom F).map_det _).symm
  rw [he]
  rcases hd with hd|hd <;> simp [hd]

theorem no_unit_root (ha : Units A) (ht : t*t = 1)
    (hx : Walks.liftM F A *ᵥ x = t • x) : x = 0 := by
  refine (null_ker (A := Walks.pencil A t)).mp ?_ x ((pencil_ker x).mpr hx)
  rcases sq_eq_one_iff.mp (show t^2 = 1 by rw [sq,ht]) with rfl|rfl
  · have he : Walks.pencil A (1 : F) = Walks.liftM F (signed (-1) A) := by
      ext i j
      by_cases hi : i = j <;>
        simp [Walks.pencil,Walks.liftM,signed,hi]; ring
    rw [he]
    exact sign_null ha _ (by norm_num)
  · have he : Walks.pencil A (-1 : F) = -Walks.liftM F (signed 1 A) := by
      ext i j
      by_cases hi : i = j <;>
        simp [Walks.pencil,Walks.liftM,signed,hi]; ring
    rw [he,null_neg]
    exact sign_null ha _ (by norm_num)

theorem uniform_space {a : ℕ} {G : SimpleGraph I} (h : Patterns.Uniform G a) (t : F) :
    left (G.adjMatrix ℤ) t ∅ ≤ a := by
  rw [left_empty,← null_neg]
  have he : -(Walks.pencil (G.adjMatrix ℤ) t) =
      Polynomial.aeval (Walks.liftM F (G.adjMatrix ℤ)) (Polynomial.X - Polynomial.C t) := by
    rw [map_sub,Polynomial.aeval_X,Polynomial.aeval_C,Algebra.algebraMap_eq_smul_one,
      Walks.pencil,neg_sub]
  rw [he]
  exact Krylov.uniform_linear h t

end Input
end ConnectedDS
