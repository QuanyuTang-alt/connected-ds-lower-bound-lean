module

public import ConnectedDS.Transmission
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

variable {U H : Type} [Fintype U] [DecidableEq U] [Fintype H] [DecidableEq H]
    {s : H → ℕ} {B : Matrix U U ℝ} {A : Matrix U H ℝ}

variable {K : Type} [Fintype K] [DecidableEq K] {v : K → U} {t : ℝ} {f : H → K}
    {E : Matrix K K ℝ} {l : H}

variable {i : K} {z W : K → ℝ} {η e : ℝ}

@[expose] def tailSize (i : K) (z : K → ℝ) := ∑ j ∈ univ.erase i, |z j|

@[expose] def NormBound (E : Matrix K K ℝ) (e : ℝ) := ∀ a b, |E a b| ≤ e

structure Feed (E : Matrix K K ℝ) (W : K → ℝ) (i : K) (z : K → ℝ) : Prop where
  off : ∀ j, j ≠ i → z j = W j * (z j + (E *ᵥ z) j)

structure Weak (W : K → ℝ) (E : Matrix K K ℝ) (η e : ℝ) : Prop where
  mass : ∑ j, |W j| ≤ η
  entries : NormBound E e
  pos : 0 ≤ e
  tiny : e ≤ 1/100
  sparse : η ≤ 1/100

theorem tail_ge (i : K) (z : K → ℝ) : 0 ≤ tailSize i z :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem coord_tail (z : K → ℝ) {j : K} (hj : j ≠ i) : |z j| ≤ tailSize i z :=
  single_le_sum (fun k _ => abs_nonneg (z k)) (mem_erase.mpr ⟨hj,mem_univ _⟩)

theorem total_size (i : K) (z : K → ℝ) : ∑ j, |z j| = |z i| + tailSize i z :=
  (add_sum_erase univ (fun j => |z j|) (mem_univ i)).symm

theorem NormBound.action (h : NormBound E e) (z : K → ℝ) (i j : K) :
    |(E *ᵥ z) j| ≤ e * (|z i| + tailSize i z) := by
  rw [← total_size,Finset.mul_sum,mulVec,dotProduct]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => by
    rw [abs_mul];exact mul_le_mul_of_nonneg_right (h _ _) (abs_nonneg _))

theorem Weak.tail (h : Weak W E η e) (i : K) : tailSize i W ≤ η := by
  have hh := h.mass
  rw [total_size i] at hh
  linarith [abs_nonneg (W i)]

theorem Weak.nonneg (h : Weak W E η e) : 0 ≤ η :=
  (sum_nonneg fun j _ => abs_nonneg (W j)).trans h.mass

theorem Weak.at_coord (h : Weak W E η e) (j : K) : |W j| ≤ η :=
  (single_le_sum (fun k _ => abs_nonneg (W k)) (mem_univ j)).trans h.mass

theorem Feed.tail (q : Feed E W i z) (h : Weak W E η e) :
    tailSize i z ≤ 2 * η * e * |z i| := by
  let L := tailSize i z + e*(|z i|+tailSize i z)
  have he : tailSize i z ≤ η * L := by
    have hl : 0 ≤ L := add_nonneg (tail_ge ..)
      (mul_nonneg h.pos (add_nonneg (abs_nonneg _) (tail_ge ..)))
    apply le_trans _ (mul_le_mul_of_nonneg_right (h.tail i) hl)
    rw [tailSize,tailSize,Finset.sum_mul]
    apply sum_le_sum
    intro j hj
    have hh := (abs_add_le (z j) ((E *ᵥ z) j)).trans
      (add_le_add (coord_tail z (mem_erase.mp hj).1) (h.entries.action z i j))
    exact (congrArg abs (q.off j (mem_erase.mp hj).1)).le.trans
      (by rw [abs_mul];exact mul_le_mul_of_nonneg_left hh (abs_nonneg _))
  have ha : η*(1+e) ≤ 1/2 := by
    nlinarith [h.sparse,h.tiny,h.pos]
  unfold L at he
  linarith [mul_le_mul_of_nonneg_right ha (tail_ge i z)]

end Reader
end ConnectedDS
