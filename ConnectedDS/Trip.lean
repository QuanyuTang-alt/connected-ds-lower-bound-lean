module

public import ConnectedDS.Turn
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

variable {V I K : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {A B M : Matrix V V ℝ} {E : Matrix V I ℝ} {D : Matrix I I ℝ}

@[expose] def trip (E : Matrix V I ℝ) : Matrix (WithPaths V) (WithPaths I) ℝ :=
  fromBlocks (fromBlocks E 0 0 E) 0 0 E

omit [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] in
theorem trip_T (E : Matrix V I ℝ) : (trip E)ᵀ = trip Eᵀ := by
  simp [trip,fromBlocks_transpose]

omit [DecidableEq V] [Fintype V] [DecidableEq I] in
theorem trip_mul (E : Matrix V I ℝ) (X : Matrix I K ℝ) :
    trip E * trip X = trip (E * X) := by
  simp [trip,fromBlocks_multiply]

omit [DecidableEq V] [Fintype I] in
theorem trip_orth (h : Eᵀ * E = 1) : (trip E)ᵀ * trip E = 1 := by
  rw [trip_T,trip_mul,h]
  simp [trip,← fromBlocks_one]

@[expose] def tower (A J : Matrix V V ℝ) : Matrix (WithPaths V) (WithPaths V) ℝ :=
  fromBlocks (fromBlocks A J J 0) (fromRows 0 J) (fromCols 0 J) 0

omit [DecidableEq V] [DecidableEq I] in
theorem tower_mul (A J : Matrix V V ℝ) (D L : Matrix I I ℝ)
    (ha : A * E = E * D) (hj : J * E = E * L) :
    tower A J * trip E = trip E * tower D L := by
  simp [tower,trip,fromBlocks_multiply,ha,hj,fromBlocks_mul_fromRows,fromCols_mul_fromBlocks,
    fromRows_mul,mul_fromCols]

omit [DecidableEq V] [Fintype V] in
theorem tower_symm (ha : Aᵀ = A) {J : Matrix V V ℝ} (hj : Jᵀ = J) :
    (tower A J)ᵀ = tower A J := by
  have ha' (i j) : A j i = A i j := congrFun (congrFun ha i) j
  have hj' (i j) : J j i = J i j := congrFun (congrFun hj i) j
  ext ((i|i)|i) ((j|j)|j) <;> simp [tower] <;> first | exact ha' _ _ | exact hj' _ _

theorem Sector.triplet (h : Sector A E D) :
    Sector (withPaths A) (trip E) (withPaths D) :=
  ⟨trip_orth h.orth,tower_symm h.sym (transpose_one),
    tower_mul A 1 D 1 h.act (by simp)⟩

omit [Fintype V] [DecidableEq V] in
theorem trip_tower (A : Matrix I I ℝ) (E : Matrix V I ℝ) :
    trip E * withPaths A * (trip E)ᵀ = tower (E * A * Eᵀ) (E * Eᵀ) := by
  rw [trip_T]
  simp [tower,trip,withPaths,fromBlocks_multiply,fromBlocks_mul_fromRows,fromCols_mul_fromBlocks,
    fromRows_mul,mul_fromCols]

@[expose] def tripleZero (Y : Matrix V K ℝ) : Matrix (WithPaths V) K ℝ :=
  fromRows (fromRows Y 0) 0

omit [DecidableEq V] [Fintype V] [DecidableEq I] in
theorem trip_zero (E : Matrix V I ℝ) (Y : Matrix I K ℝ) :
    trip E * tripleZero Y = tripleZero (E * Y) := by
  simp [trip,tripleZero,fromBlocks_mul_fromRows]

end Cells
end ConnectedDS
