module

public import ConnectedDS.Forcing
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

set_option linter.unusedSectionVars false

variable {V J I : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  [Fintype I] [DecidableEq I]

variable {M : Matrix V V ℝ}

variable {U K L : Type} [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K]
    [Fintype L] [DecidableEq L] {p : L × K → ℕ} {α : L × K → ℝ}
    {f f' : L × K → U} {v : K → U} {n P b D g W : ℝ} {o : L}

/-- Contribution from a row to the weight at a specified vertex. -/
@[expose] def packet (p : L × K → ℕ) (f : L × K → U) (u : U) (t : ℝ) (r : L) :=
  ∑ j, if u = f (r,j) then weight t (p (r,j)) else 0

@[expose] def localSum (p : L × K → ℕ) (f : L × K → U) (t : ℝ) (r : L) (i : K) :=
  ∑ j ∈ univ.erase i, if f (r,i) = f (r,j) then weight t (p (r,j)) else 0

theorem split_sum (p : L × K → ℕ) (f : L × K → U) (t : ℝ) (r : L) (i : K) :
    rest p f (r,i) t (f (r,i)) = localSum p f t r i +
      ∑ a ∈ univ.erase r, packet p f (f (r,i)) t a := by
  let G := fun k => if f (r,i) = f k then weight t (p k) else 0
  have he : ∑ k, G k = ∑ a, packet p f (f (r,i)) t a := Fintype.sum_prod_type G
  rw [← add_sum_erase univ G (mem_univ (r,i)),← add_sum_erase univ _ (mem_univ r)] at he
  have hf : packet p f (f (r,i)) t r = G (r,i) + localSum p f t r i :=
    (add_sum_erase univ (fun j => G (r,j)) (mem_univ i)).symm
  rw [hf,add_assoc] at he
  exact add_left_cancel he

theorem local_zero (p : L × K → ℕ) {f : L × K → U} (t : ℝ) (r : L) (i : K)
    (hi : Function.Injective (fun j => f (r,j))) : localSum p f t r i = 0 := by
  apply sum_eq_zero
  intro j hj
  have hn : f (r,i) ≠ f (r,j) := fun hh => (mem_erase.mp hj).1 (hi hh).symm
  simp [hn]

structure Separate (p : L × K → ℕ) (α : L × K → ℝ) (b D n P : ℝ) : Prop where
  pos : 0 < b
  width : 0 < D
  near : ∀ r i j, i ≠ j → p (r,j) ≤ p (r,i) →
    0 < α (r,i) - p (r,j) ∧ α (r,i) - p (r,j) ≤ D
  cover : ∀ r i, 2*D ≤ α (r,i)
  apart : ∀ r i a j, a ≠ r → b ≤ |α (r,i)-p (a,j)|
  far : ∀ r i, b ≤ α (r,i)
  budget : 2 * (Fintype.card (L × K):ℝ) * (2/b) + 8*(10*n/P^2) < 1/(2*D)

theorem Separate.distant (q : Separate p α b D n P) (f : L × K → U) (u : U)
    (r : L) (i : K) :
    |∑ a ∈ univ.erase r, packet p f u (α (r,i)) a| ≤
      (Fintype.card (L × K) : ℝ) * (2/b) := by
  have he (a : L) (ha : a ∈ univ.erase r) :
      |packet p f u (α (r,i)) a| ≤ Fintype.card K * (2/b) := by
    have hh (j : K) :
        |if u = f (a,j) then weight (α (r,i)) (p (a,j)) else 0| ≤ 2/b := by
      split_ifs
      · exact weight_abs q.pos (q.far _ _) (q.apart _ _ _ _ (mem_erase.mp ha).1)
      rw [abs_zero];exact div_nonneg (by norm_num) q.pos.le
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa using sum_le_sum (s := univ) (fun j _ => hh j)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum he).trans ?_)
  rw [sum_const,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul,mul_assoc]
  have hb := q.pos
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ (univ.erase r)) (by positivity)

end Reader
end ConnectedDS
