module

public import ConnectedDS.Masks
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Cells
variable {B d : ℕ} {R K L D : Type} {a b : Fin B → L}
  {T : Board B R K L D} {u : Mirror (Fin B) (Fin B)}

variable [Fintype R]

@[expose] def shuffle (R : Type) (u : Mirror (Fin B) (Fin B)) :
    Matrix (Modes B R) (Modes B R) ℝ :=
  Matrix.of fun x y => u.mat x.1 y.1 * delta x.2 y.2

theorem shuffle_mul (f : Modes B R → ℝ) (j : Fin B) (z : Local R) :
    (shuffle R u *ᵥ f) (j,z) = u.apply (fun k => f (k,z)) j := by
  rw [← u.mul_mat,mulVec,dotProduct,Fintype.sum_prod_type]
  simp [shuffle,delta,ite_mul,mul_ite,mulVec,dotProduct]

theorem shuffle_rot (u : Mirror (Fin B) (Fin B)) : Rotation (shuffle R u) := by
  ext ⟨j,z⟩ ⟨k,t⟩
  have hu : u.matᵀ * u.mat = 1 := u.mat_rotation
  have he := congrFun (congrFun hu j) k
  rw [Matrix.mul_apply,Matrix.one_apply] at he
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]
  by_cases hz : z = t
  · subst t;simpa [shuffle,delta,mul_ite,ite_mul] using he
  · simp [shuffle,delta,mul_ite,ite_mul,hz,Ne.symm hz]

theorem shuffle_comm (T : Board B R K L D) (u : Mirror (Fin B) (Fin B)) :
    T.bankMatrix * shuffle R u = shuffle R u * T.bankMatrix := by
  ext ⟨j,z⟩ ⟨k,t⟩
  simp [Matrix.mul_apply,Fintype.sum_prod_type,shuffle,Board.bankMatrix,delta,
    ite_mul,mul_ite,mul_comm]

namespace Board
variable (T : Board B R K L D) (a b : Fin B → L) (u : Mirror (Fin B) (Fin B))

@[expose] def mover := blend (T.bank a) (T.bank b) (shuffle R u)

theorem mover_spine : T.mover a b u * spine B R = spine B R := by
  have he (l : Fin B → L) : (T.bank l)ᵀ * spine B R = 0 := by
    simpa using congrArg Matrix.transpose (T.bank_perp l)
  apply blend_apply
  · rw [project,project,he,he,Matrix.mul_zero,Matrix.mul_zero]
  · rw [he,he,Matrix.mul_zero]

theorem mover_turn : Turn (T.hushed a) (T.hushed b) (T.mover a b u) :=
  T.conjugate a b (shuffle_rot u) (shuffle_comm T u)
end Board

theorem move_of {f g : Site B R → ℝ}
    (hr : rest (fibre B R) *ᵥ f = rest (fibre B R) *ᵥ g)
    (hp : ∀ z : Local R, u.apply (fun j => f ⬝ᵥ (T.bank a).col (j,z)) =
      fun j => g ⬝ᵥ (T.bank b).col (j,z)) :
    T.mover a b u *ᵥ f = g := by
  have hb : shuffle R u *ᵥ ((T.bank a)ᵀ *ᵥ f) = (T.bank b)ᵀ *ᵥ g := by
    funext ⟨j,z⟩
    rw [shuffle_mul]
    have h := congrFun (hp z) j
    simp only [dotProduct_comm f,dotProduct_comm g] at h
    exact h
  rw [Board.mover,blend,add_mulVec,← mulVec_mulVec,← mulVec_mulVec,hb,T.bank_rest,hr,
    ← T.bank_rest b,rest,sub_mulVec,one_mulVec,← mulVec_mulVec,sub_add_cancel]

end Cells
end ConnectedDS
