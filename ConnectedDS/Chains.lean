module

public import ConnectedDS.ContinuantCoprime
public import ConnectedDS.CoprimeLift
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

/-- A triple copy of each ordinary edge makes all path matrices
congruent to the identity modulo three. This gives an algebraic
separation from the even chain without any interval estimates. -/
@[expose] def row (a : ℤ) : ℤ × ℤ := (1 + 3*a,9)
@[expose] def path (s : List ℤ) := cont (s.map row)

@[expose] def weight (j : ℕ) : ℤ := 5^j
@[expose] def diagonal (j : ℕ) : ℤ := 1 + 12*weight j
@[expose] def layers (j : ℕ) : ℕ → List (ℤ × ℤ)
  | 0 => []
  | n+1 => (diagonal j,weight j) :: (diagonal j,1) :: layers j n

@[simp] theorem layers_length (j r : ℕ) : (layers j r).length = 2*r := by
  induction r with
  | zero => rfl
  | succ n ih => simp only [layers,List.length_cons,ih]; omega

@[expose] def Q (j r : ℕ) := (cont (layers j r)).1
@[expose] def P (j r : ℕ) := (cont (layers j r)).2
@[expose] def K (s : List ℤ) := (path s).1

@[simp] theorem degree_K (s : List ℤ) : (K s).natDegree = 6*s.length := by
  simpa only [K,path,List.length_map] using (cont_degree (s.map row)).2

theorem monic_K (s : List ℤ) : (K s).Monic := (cont_degree _).1

theorem monic_Q (j r : ℕ) : (Q j r).Monic := (cont_degree _).1

@[simp] theorem degree_Q (j r : ℕ) : (Q j r).natDegree = 6*(2*r) := by
  rw [Q,(cont_degree _).2,layers_length]

@[simp] theorem K_nil : K [] = 1 := rfl
@[simp] theorem path_tail (a : ℤ) (s : List ℤ) : (path (a::s)).2 = K s := rfl
@[simp] theorem path_nil : path [] = (1,0) := rfl

theorem recurrence (a : ℤ) (s : List ℤ) :
    K (a::s) = factor (1+3*a) * K s - C 9 * T^2 * (path s).2 := rfl

theorem Q_step (j r : ℕ) :
    Q j (r+1) = factor (diagonal j) * P j (r+1) - C (weight j) * T^2 * Q j r := rfl

theorem rat_C_unit {n : ℤ} (h : n ≠ 0) : IsUnit (ratPoly (C n)) := by
  rw [ratPoly_C]
  exact (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr h : (n : ℚ) ≠ 0)).map C

theorem K_T (s : List ℤ) : IsCoprime (ratPoly (K s)) (ratPoly T) :=
  cont_T _ (rat_C_unit (by decide)) _

theorem K_tau (s : List ℤ) : IsCoprime (ratPoly (K s)) (ratPoly tau) := by
  apply (K_T s).of_isCoprime_of_dvd_right
  rw [T,map_mul,map_pow,sq]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

theorem K_next (a : ℤ) (s : List ℤ) :
    IsCoprime (ratPoly (K (a::s))) (ratPoly (K s)) := by
  apply consecutive ratPoly (rat_C_unit (by decide)) (s := (a::s).map row)
  intro v hv
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hv
  exact rat_C_unit (by simp [row])

end PathPoly
end ConnectedDS
