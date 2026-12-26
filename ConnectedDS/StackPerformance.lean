module

public import ConnectedDS.Performance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Filter
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Cells

variable {V W I J K : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [DecidableEq K]
set_option linter.unusedSectionVars false

theorem shift_both (A : Matrix V V ℝ) (D : Matrix W W ℝ) (t : ℝ) :
    shift (fromBlocks A 0 0 D) t = fromBlocks (shift A t) 0 0 (shift D t) := by
  ext (i|i) (j|j) <;> simp [shift,Matrix.one_apply]

theorem both_pair (A : Matrix V V ℝ) (D : Matrix W W ℝ) (Y : Matrix V K ℝ) (Z : Matrix W K ℝ)
    (ha : IsUnit A.det) (hd : IsUnit D.det) :
    compression (fromBlocks A 0 0 D) (fromRows Y Z) = compression A Y + compression D Z := by
  have hf : IsUnit (fromBlocks A 0 0 D).det := by rw [det_fromBlocks_zero₁₂];exact ha.mul hd
  have he : (fromBlocks A 0 0 D)⁻¹ * fromRows Y Z = fromRows (A⁻¹ * Y) (D⁻¹ * Z) := by
    apply solve_mul hf
    simp [fromBlocks_mul_fromRows,← Matrix.mul_assoc,mul_nonsing_inv _ ha,mul_nonsing_inv _ hd]
  simp only [compression,Matrix.mul_assoc,he,transpose_fromRows,fromCols_mul_fromRows]

theorem Performs.both {A : Matrix V V ℝ} {Y : Matrix V K ℝ} {D : Matrix W W ℝ}
    {Z : Matrix W K ℝ} {p q f g} (h : Performs A Y p f) (l : Performs D Z q g) :
    Performs (fromBlocks A 0 0 D) (fromRows Y Z) (p*q) (f+g) := by
  unfold Performs at *
  filter_upwards [h,l,(shift_asymptotics (tendsto_const_nhds (x := A))).1,
    (shift_asymptotics (tendsto_const_nhds (x := D))).1] with t ht hl ha hd
  rw [shift_both,det_fromBlocks_zero₁₂,both_pair _ _ _ _ ha hd,ht.1,hl.1,ht.2,hl.2]
  simp [diagonal_add]

@[expose] def pile (Y : I → Matrix V K ℝ) : Matrix (V × I) K ℝ :=
  Matrix.of fun x k => Y x.2 x.1 k

theorem shift_pile (A : I → Matrix V V ℝ) (t : ℝ) :
    shift (blockDiagonal A) t = blockDiagonal (fun i => shift (A i) t) := by
  ext ⟨x,i⟩ ⟨y,j⟩
  by_cases h : i = j <;> simp [shift,Matrix.one_apply,blockDiagonal_apply,h]

theorem pile_pair (A : I → Matrix V V ℝ) (Y : I → Matrix V K ℝ) (h : ∀ i, IsUnit (A i).det) :
    compression (blockDiagonal A) (pile Y) = ∑ i, compression (A i) (Y i) := by
  have hu : IsUnit (blockDiagonal A).det := by
    rw [det_blockDiagonal]
    exact isUnit_iff_ne_zero.mpr (prod_ne_zero_iff.mpr (fun i _ => (h i).ne_zero))
  have he : (blockDiagonal A)⁻¹ * pile Y = pile (fun i => (A i)⁻¹ * Y i) := by
    apply solve_mul hu
    ext ⟨x,i⟩ k
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    have hh : A i * ((A i)⁻¹ * Y i) = Y i := by
      rw [← Matrix.mul_assoc,mul_nonsing_inv _ (h i),Matrix.one_mul]
    simpa [blockDiagonal_apply,pile,Matrix.mul_apply,ite_mul] using congrFun (congrFun hh x) k
  rw [compression,Matrix.mul_assoc,he]
  ext k l
  rw [Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro i _
  rw [compression,Matrix.mul_assoc,Matrix.mul_apply]
  rfl

theorem Performs.pile {A : I → Matrix V V ℝ} {Y : I → Matrix V K ℝ}
    {p : I → ℝ → ℝ} {f : I → ℝ → K → ℝ} (h : ∀ i, Performs (A i) (Y i) (p i) (f i)) :
    Performs (blockDiagonal A) (Cells.pile Y) (∏ i, p i) (∑ i, f i) := by
  unfold Performs at *
  have hu : ∀ᶠ t in atTop, ∀ i, IsUnit (shift (A i) t).det :=
    eventually_all.mpr (fun i => (shift_asymptotics (tendsto_const_nhds (x := A i))).1)
  filter_upwards [eventually_all.mpr h,hu] with t ht ha
  rw [shift_pile,det_blockDiagonal,pile_pair _ _ ha]
  constructor
  · rw [Finset.prod_apply];exact prod_congr rfl fun i _ => (ht i).1
  · simp only [fun i => (ht i).2,Finset.sum_apply]
    ext i j
    by_cases he : i = j <;> simp [he]

end Cells
end ConnectedDS
