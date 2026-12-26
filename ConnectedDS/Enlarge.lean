module

public import ConnectedDS.GoodBorder
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Border
variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K]

/-- Extend without changing any of the old entries. All added entries
are even off the main diagonal and odd on it. -/
structure Adds (A : Matrix I I ℤ) (M : Matrix (I ⊕ J) (I ⊕ J) ℤ) : Prop where
  keep : ∀ i j, M (.inl i) (.inl j) = A i j
  parity : reduceM 2 M = fromBlocks (reduceM 2 A) 0 0 1
  symm : Mᵀ = M

variable {A : Matrix I I ℤ} {M : Matrix (I ⊕ J) (I ⊕ J) ℤ}
  {N : Matrix ((I ⊕ J) ⊕ K) ((I ⊕ J) ⊕ K) ℤ}

omit [Fintype I] [DecidableEq I] [Fintype J] in
theorem adds_grow (hs : Aᵀ = A) {Z : Matrix I J ℤ} {D : Matrix J J ℤ}
    (hz : reduceM 2 Z = 0) (hd : reduceM 2 D = 1) (hD : Dᵀ = D) :
    Adds A (grow A Z D) := by
  refine ⟨fun _ _ => rfl,?_,?_⟩
  · unfold reduceM at *
    rw [grow,fromBlocks_map,transpose_map,hz,hd,transpose_zero]
  · rw [grow,fromBlocks_transpose,hs,hD,transpose_transpose]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem bounded_grow {Z : Matrix I J ℤ} {D : Matrix J J ℤ} {a b c m : ℕ}
    (ha : Bounded A a) (hb : Bounded Z b) (hc : Bounded D c)
    (ham : a ≤ m) (hbm : b ≤ m) (hcm : c ≤ m) :
    Bounded (grow A Z D) m := by
  rintro (i|i) (j|j)
  · exact (ha i j).trans (Int.ofNat_le.mpr ham)
  · exact (hb i j).trans (Int.ofNat_le.mpr hbm)
  · exact (hb j i).trans (Int.ofNat_le.mpr hbm)
  · exact (hc i j).trans (Int.ofNat_le.mpr hcm)

omit [Fintype I] [DecidableEq I] [Fintype J] [Fintype K] in
theorem Adds.combine (h : Adds A M) (g : Adds M N) (e : I ⊕ (J ⊕ K) ≃ (I ⊕ J) ⊕ K)
    (he : e = (Equiv.sumAssoc I J K).symm) : Adds A (N.submatrix e e) := by
  subst e
  refine ⟨fun i j => (g.keep _ _).trans (h.keep i j),?_,?_⟩
  · change (reduceM 2 N).submatrix _ _ = _
    rw [g.parity,h.parity]
    ext (i|i|i) (j|j|j) <;> simp [Matrix.one_apply]
  · rw [transpose_submatrix,g.symm]

omit [Fintype I] [DecidableEq I] in
theorem adds_one (hs : Aᵀ = A) {x : I → ℤ} (he : ∀ i, Even (x i)) :
    Adds A (oneMore A x 1) := by
  apply adds_grow hs
  · ext i j; exact (he i).intCast_zmod_two
  · ext ⟨⟩ ⟨⟩; exact Int.cast_one
  · rfl

end Border
end ConnectedDS
