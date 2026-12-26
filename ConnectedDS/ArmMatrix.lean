module

public import ConnectedDS.FiveTips
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Reader

namespace Arms

set_option linter.unusedSectionVars false

open Border

variable {V W U K : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K]

variable (A : Matrix V V ℤ) (Z : Matrix V K ℤ)

/-- The five vertices in the order d, b, a, u, r (r is the leaf adjacent to u). -/
@[expose] def stack (F : Matrix V K ℤ) (d b a u r : Matrix K K ℤ) : Matrix (Wing V K) K ℤ :=
  fromRows F (fromRows (fromRows (fromRows d b) a) (fromRows u r))

@[expose] def headCols (Z : Matrix V K ℤ) : Matrix V (Triple K) ℤ :=
  fromCols (fromCols Z 0) 0

@[expose] def tipCols (Z : Matrix V K ℤ) : Matrix V (Tips K) ℤ := fromCols (headCols Z) 0

@[expose] def edge (K : Type) [DecidableEq K] : Matrix (K ⊕ K) (K ⊕ K) ℤ :=
  grow 0 1 0

@[expose] def path (D : Matrix K K ℤ) : Matrix (Triple K) (Triple K) ℤ :=
  grow (grow D 1 0) (fromRows 0 1) 0

@[expose] def tips (K : Type) [DecidableEq K] : Matrix (Tips K) (Tips K) ℤ :=
  fromBlocks (path 0) 0 0 (edge K)

@[expose] def arm : Matrix (Wing V K) (Wing V K) ℤ := grow A (tipCols Z) (tips K)

@[expose] def start (V K : Type) [DecidableEq K] : Matrix (Wing V K) K ℤ :=
  stack 0 0 0 1 1 0

@[expose] def middle (V K : Type) [DecidableEq K] : Matrix (Wing V K) K ℤ :=
  stack 0 0 1 0 0 1

@[expose] def tipD (V K : Type) [DecidableEq K] : Matrix (Wing V K) K ℤ :=
  stack 0 1 0 0 0 0

@[expose] def clique (K : Type) [DecidableEq K] : Matrix K K ℤ :=
  of fun i j => if i=j then 0 else 1

@[expose] def core : Matrix (Core V K) (Core V K) ℤ := grow (arm A Z) (start V K) (clique K)

theorem clique_good : Adjacency (clique K) := by
  refine ⟨fun i j => ?_,?_,by intro i;simp [clique]⟩
  · by_cases h : i=j <;> simp [clique,h,Bit]
  ext i j
  simp [clique,eq_comm]

theorem path_good {D : Matrix K K ℤ} (h : Adjacency D) : Adjacency (path D) :=
  (h.grow adjacency_zero binary_one).grow adjacency_zero (binary_zero.rows binary_one)

theorem tips_good : Adjacency (tips K) := by
  have h : Adjacency (edge K) := adjacency_zero.grow adjacency_zero binary_one
  simpa [grow,tips] using (path_good adjacency_zero).grow h binary_zero

theorem start_bit : ConnectedDS.Binary (start V K) :=
  binary_zero.rows (((binary_zero.rows binary_zero).rows binary_one).rows
    (binary_one.rows binary_zero))

theorem arm_good (ha : Adjacency A) (hz : ConnectedDS.Binary Z) : Adjacency (arm A Z) :=
  ha.grow tips_good (((hz.cols binary_zero).cols binary_zero).cols binary_zero)

theorem core_good (ha : Adjacency A) (hz : ConnectedDS.Binary Z) : Adjacency (core A Z) :=
  (arm_good A Z ha hz).grow clique_good start_bit

theorem stack_pair (F G : Matrix V K ℤ) (d b a u r d' b' a' u' r' : Matrix K K ℤ) :
    (stack F d b a u r)ᵀ * stack G d' b' a' u' r' =
      Fᵀ * G + (((dᵀ * d' + bᵀ * b') + aᵀ * a') + (uᵀ * u' + rᵀ * r')) := by
  simp only [stack,transpose_fromRows,fromCols_mul_fromRows]

theorem arm_mul (F : Matrix V K ℤ) (d b a u r : Matrix K K ℤ) :
    arm A Z * stack F d b a u r =
      stack (A*F + Z*d) (Zᵀ*F + b) (d+a) b r u := by
  simp only [arm,grow,tips,edge,path,stack,headCols,tipCols,
    transpose_fromCols,transpose_fromRows,transpose_one,transpose_zero,
    fromBlocks_mul_fromRows,fromCols_mul_fromRows,fromRows_mul,
    Matrix.zero_mul,Matrix.one_mul,add_zero,zero_add]
  ext (i|(((i|i)|i)|(i|i))) j <;> simp

theorem arm_start : arm A Z * start V K = middle V K := by
  simp only [start,arm_mul,middle,Matrix.mul_zero,zero_add,add_zero]

theorem arm_center : center (arm A Z) (start V K) = tipD V K := by
  rw [center,arm_start,middle,arm_mul,start,tipD]
  ext (i|(((i|i)|i)|(i|i))) j <;> simp [stack]

theorem arm_good_jets : Jets (arm A Z) (start V K) := by
  constructor
  all_goals try simp only [arm_start,arm_center]
  all_goals simp only [middle,tipD,start,arm_mul,stack_pair,
    transpose_one,transpose_zero,Matrix.mul_zero,Matrix.zero_mul,Matrix.mul_one,
    add_zero,zero_add,two_smul]

@[expose] def nextD : Matrix (Wing V K) K ℤ := stack Z 0 1 0 0 0

@[expose] def lastD : Matrix (Wing V K) K ℤ := stack (A*Z) (Zᵀ*Z+1) 0 1 0 0

theorem arm_d : arm A Z * tipD V K = nextD Z := by simp [tipD,arm_mul,nextD]

theorem arm_next : arm A Z * nextD Z = lastD A Z := by simp [nextD,lastD,arm_mul]

end Arms

end Reader
end ConnectedDS
