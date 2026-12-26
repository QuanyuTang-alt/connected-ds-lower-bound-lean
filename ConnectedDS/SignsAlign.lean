module

public import ConnectedDS.ExtraIndices
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Border
variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] {b : ℕ} {A B : Matrix I I ℤ}

@[expose] def swapTail (I J K : Type) : I ⊕ (J ⊕ K) ≃ I ⊕ (K ⊕ J) :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm J K)

omit [Fintype I] [DecidableEq I] [Fintype J] [Fintype K] in
theorem Adds.flip {N : Matrix (I ⊕ (K ⊕ J)) (I ⊕ (K ⊕ J)) ℤ} (h : Adds A N) :
    Adds A (N.submatrix (swapTail I J K) (swapTail I J K)) := by
  refine ⟨fun i j => h.keep i j,?_,by rw [transpose_submatrix,h.symm]⟩
  change (reduceM 2 N).submatrix _ _ = _
  rw [h.parity]
  ext (i|i|i) (j|j|j) <;> simp [swapTail,Matrix.one_apply]

theorem align {P : Matrix (I ⊕ J) (I ⊕ J) ℤ} {Q : Matrix (I ⊕ K) (I ⊕ K) ℤ}
    (hb : 1 ≤ b)
    (hp : Adds A P) (hp' : Bounded P b) (hp₁ : |P.det| = 1)
    (hq : Adds B Q) (hq' : Bounded Q b) (hq₁ : |Q.det| = 1) :
    ∃ M N : Matrix (I ⊕ (J ⊕ K)) (I ⊕ (J ⊕ K)) ℤ,
      (Adds A M ∧ Bounded M b ∧ |M.det| = 1) ∧
      (Adds B N ∧ Bounded N b ∧ |N.det| = 1) ∧ ∀ j : J ⊕ K,
        (M (.inr j) (.inr j) + 1)/2 % 2 = (N (.inr j) (.inr j) + 1)/2 % 2 := by
  let f := fun j => P (.inr j) (.inr j)
  let g := fun k => Q (.inr k) (.inr k)
  let e := swapTail I J K
  refine ⟨pad P g,(pad Q f).submatrix e e,
    ⟨hp.pad g,pad_bound hp' hb g,by rw [pad_det,hp₁]⟩,
    ⟨(hq.pad f).flip,(fun i j => pad_bound hq' hb f (e i) (e j)),
      by rw [det_submatrix_equiv_self,pad_det,hq₁]⟩,?_⟩
  rintro (j|k)
  · change (f j + 1)/2 % 2 = (diagonal (fun i => spare (f i)) j j + 1)/2 % 2
    rw [diagonal_apply_eq]
    exact (spare_value (hp.diag j)).symm
  · change (diagonal (fun i => spare (g i)) k k + 1)/2 % 2 = (g k + 1)/2 % 2
    rw [diagonal_apply_eq]
    exact spare_value (hq.diag k)

end Border
end ConnectedDS
