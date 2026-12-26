module

public import ConnectedDS.ReadColumns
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

namespace Mirror
variable {V W : Type} [Fintype V] [Fintype W]
  {A : Matrix V V ℝ} {B : Matrix W W ℝ} {u : Mirror V W} {x y z : V → ℝ}

theorem Reads.diff (hx : u.Reads x) (hy : u.Reads y) (h : ∀ i, y i = 1 → x i = 1) :
    u.Reads (x-y) := by
  constructor
  · intro i
    rcases hy.1 i with e|e
    · simpa [e] using hx.1 i
    · simp [h i e,e,Binary]
  · intro j
    rw [map_sub,Pi.sub_apply]
    rcases hy.2 j with e|e
    · simpa [e] using hx.2 j
    · simp [hy.subset hx h j e,e,Binary]

theorem Reads.hit (hx : u.Reads x) (hy : u.Reads y)
    (j : W) (hj : u.apply x j = 1) (hj' : u.apply y j = 1) :
    ∃ i, x i = 1 ∧ y i = 1 := by
  by_contra! hn
  have hh : u.apply x ⬝ᵥ u.apply y = 0 := by
    rw [u.dot]
    apply sum_eq_zero
    intro i _
    rcases hx.1 i with h|h
    · rw [h,zero_mul]
    · rw [(hy.1 i).resolve_right (hn i h),mul_zero]
  have hp := (sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (hx.2 i).bounds.1 (hy.2 i).bounds.1)).mp hh j (mem_univ _)
  simp [hj,hj'] at hp

theorem Carries.edge (h : u.Carries A B y) (hx : u.Reads x) (hy : u.Reads y)
    (hb : ∀ i j, Binary (B i j)) {v w : W} (he : B v w = 1)
    (hv : u.apply x v = 1) (hw : u.apply y w = 1) :
    ∃ i j, x i = 1 ∧ y j = 1 ∧ A i j ≠ 0 := by
  by_contra! hn
  have hh : u.apply x ⬝ᵥ (B *ᵥ u.apply y) = 0 := by
    rw [← h,u.dot,dotProduct]
    apply sum_eq_zero
    intro i _
    rcases hx.1 i with hi|hi
    · rw [hi,zero_mul]
    · rw [mulVec,dotProduct,mul_sum]
      apply sum_eq_zero
      intro j _
      rcases hy.1 j with hj|hj
      · rw [hj,mul_zero,mul_zero]
      · rw [hn i j hi hj,zero_mul,mul_zero]
  have hn' : ∀ i j, 0 ≤ B i j * u.apply y j :=
    fun i j => mul_nonneg (hb i j).bounds.1 (hy.2 j).bounds.1
  have hp := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hx.2 i).bounds.1
    (sum_nonneg (fun j _ => hn' i j)))).mp hh v (mem_univ _)
  rw [hv,one_mul] at hp
  have hq := (sum_eq_zero_iff_of_nonneg (fun j _ => hn' v j)).mp hp w (mem_univ _)
  simp [he,hw] at hq

theorem Reads.exclusive (hx : u.Reads x) (hy : u.Reads y)
    (h : ∀ i, x i = 1 → y i = 0) (j : W) (hj : u.apply x j = 1) :
    u.apply y j = 0 := by
  apply (hy.2 j).resolve_right
  intro hh
  obtain ⟨i,hi,hj⟩ := hx.hit hy j hj hh
  exact zero_ne_one ((h i hi).symm.trans hj)

end Mirror

end Cells
end ConnectedDS
