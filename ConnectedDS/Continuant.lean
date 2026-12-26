module

public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Polynomial
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace PathPoly

/-- After elimination of the two-edge pendants, the Gram matrix
parameter is Y/T. -/
@[expose] def tau : ℤ[X] := X^2 - 1
@[expose] def U : ℤ[X] := X * (X^2 - C 2)
@[expose] def Y : ℤ[X] := U^2
@[expose] def T : ℤ[X] := C 16 * tau^2
@[expose] def factor (a : ℤ) := Y - C a * T

theorem tau_monic : tau.Monic := by
  simpa [tau] using (monic_X_pow_sub_C (R := ℤ) 1 (by decide : (2 : ℕ) ≠ 0))
theorem U_monic : U.Monic := monic_X.mul (monic_X_pow_sub_C _ (by decide))
theorem Y_monic : Y.Monic := U_monic.pow 2

theorem degree_tau : tau.natDegree = 2 := by
  rw [tau, natDegree_sub_eq_left_of_natDegree_lt] <;> simp

theorem degree_U : U.natDegree = 3 := by
  rw [U, natDegree_mul X_ne_zero (monic_X_pow_sub_C _ (by decide)).ne_zero,
    natDegree_sub_eq_left_of_natDegree_lt] <;> simp

theorem degree_Y : Y.natDegree = 6 := by rw [Y,natDegree_pow,degree_U]
theorem degree_T : T.natDegree ≤ 4 := by
  exact natDegree_mul_le.trans (by rw [natDegree_C,natDegree_pow,degree_tau])

theorem degree_ct (a : ℤ) : (C a * T).natDegree ≤ 4 :=
  natDegree_mul_le.trans (by simpa using degree_T)

theorem factor_monic (a : ℤ) : (factor a).Monic :=
  Y_monic.sub_of_left (degree_lt_degree ((degree_ct a).trans_lt (by rw [degree_Y]; decide)))

theorem degree_factor (a : ℤ) : (factor a).natDegree = 6 := by
  rw [factor,natDegree_sub_eq_left_of_natDegree_lt,degree_Y]
  exact (degree_ct a).trans_lt (by rw [degree_Y]; decide)

theorem degree_edge (a : ℤ) : (C a * T^2).natDegree ≤ 8 :=
  natDegree_mul_le.trans (by rw [natDegree_C,zero_add,natDegree_pow]; have := degree_T; omega)

/-- Paired tridiagonal determinants after clearing denominators. Each
pair labels a diagonal and the square of its outgoing edge weight.
The final outgoing edge has no effect. -/
@[expose] def cont : List (ℤ × ℤ) → ℤ[X] × ℤ[X]
  | [] => (1,0)
  | (a,b) :: s => (factor a * (cont s).1 - C b * T^2 * (cont s).2, (cont s).1)

@[simp] theorem cont_nil : cont [] = (1,0) := rfl

theorem cont_cons (v : ℤ × ℤ) (s : List (ℤ × ℤ)) :
    cont (v :: s) = (factor v.1 * (cont s).1 - C v.2 * T^2 * (cont s).2, (cont s).1) := rfl

@[simp] theorem cont_tail (v : ℤ × ℤ) (s : List (ℤ × ℤ)) :
    (cont (v :: s)).2 = (cont s).1 := rfl

theorem cont_degree (s : List (ℤ × ℤ)) :
    (cont s).1.Monic ∧ (cont s).1.natDegree = 6*s.length := by
  induction s using List.twoStepInduction with
  | nil => simp
  | singleton v => simp [cont_cons, factor_monic, degree_factor]
  | cons_cons v w s ih ih' =>
    specialize ih' w
    rw [cont_cons]
    dsimp only
    have hm := (factor_monic v.1).mul ih'.1
    have he : (factor v.1 * (cont (w::s)).1).natDegree = 6*(v::w::s).length := by
      rw [natDegree_mul (factor_monic _).ne_zero ih'.1.ne_zero,degree_factor,ih'.2]
      simp only [List.length_cons]
      omega
    have hlt : (C v.2 * T^2 * (cont (w::s)).2).natDegree <
        (factor v.1 * (cont (w::s)).1).natDegree := by
      apply lt_of_le_of_lt natDegree_mul_le
      rw [cont_tail,ih.2,he,List.length_cons,List.length_cons]
      have := degree_edge v.2
      omega
    exact ⟨hm.sub_of_left (degree_lt_degree hlt),
      (natDegree_sub_eq_left_of_natDegree_lt hlt).trans he⟩

end PathPoly
end ConnectedDS
