module

public import ConnectedDS.FewPowers
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Module Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Krylov
open Walks
variable {I J F K : Type} [Field K] [Field F] [Fintype I] [Fintype J] [Algebra K F]

@[expose] def proj (f : Dual K F) (t : F) (x : I → F) (m : ℕ) (i : I) :=
  f (t^m*x i)

theorem project_int (f : Dual K F) (t : F) (m : ℕ) (a : ℤ) (b : F) :
    f (t^m * ((a:F)*b)) = (a:K) * f (t^m*b) := by
  rw [mul_left_comm,← zsmul_eq_mul,map_zsmul,zsmul_eq_mul]

theorem project_mul (f : Dual K F) (t : F) (m : ℕ) (A : Matrix I I ℤ) (x : I → F) :
    proj f t (Walks.liftM F A *ᵥ x) m = Walks.liftM K A *ᵥ proj f t x m := by
  funext i
  simp only [proj,mulVec,dotProduct,Walks.liftM,Matrix.map_apply,Int.coe_castRingHom,
    Finset.mul_sum,map_sum,project_int]

theorem project_dot (f : Dual K F) {v : I → ℤ} {x : I → F}
    (h : liftV F v ⬝ᵥ x = 0) (t : F) : liftV K v ⬝ᵥ proj f t x 0 = 0 := by
  have hh := congrArg (fun z => f (t^0*z)) h
  simpa only [dotProduct,liftV,Finset.mul_sum,project_int,map_sum,proj,mul_zero,map_zero] using hh

theorem projected (f : Dual K F) {t : F} {x : I → F} {z : J → F}
    {W : Matrix I I ℤ} {V : J → I → ℤ}
    (h : t • x = Walks.liftM F W *ᵥ x + ∑ j, z j • liftV F (V j)) (m : ℕ) :
    proj f t x (m+1) = Walks.liftM K W *ᵥ proj f t x m +
      ∑ j, proj f t z m j • liftV K (V j) := by
  have he : proj f t x (m+1) = proj f t (t • x) m := by
    funext i
    simp [proj,pow_succ,mul_assoc]
  rw [he,h,← project_mul]
  funext i
  simp only [proj,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    mul_add,map_add,Finset.mul_sum,map_sum,liftV]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [mul_comm (z j),project_int,mul_comm]

end Krylov
end ConnectedDS
