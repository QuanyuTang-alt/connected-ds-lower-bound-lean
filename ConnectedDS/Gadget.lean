module

public import ConnectedDS.Adjacency
public import ConnectedDS.LeafRemoval
public import ConnectedDS.WeightCopies
public import ConnectedDS.Orient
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
variable {V L J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {s : ℤ}

@[expose] def sideC (E : Matrix V J ℤ) := fromCols E (0 : Matrix V J ℤ)
@[expose] def sideD (E : Matrix V J ℤ) := fromCols (0 : Matrix V J ℤ) E

abbrev Vertex (V L J : Type) := (V ⊕ (L ⊕ L)) ⊕ ((L ⊕ L) ⊕ J)

@[expose] def gadget (X : Matrix V V ℤ) (E : Matrix V J ℤ)
    (T : Matrix L L ℤ) (P : Matrix L (J ⊕ J) ℤ) (D : Matrix V L ℤ) :=
  grow (grow X (fromCols (sideD E * Pᵀ) D) (bip T)) (leaves (sideC E * Pᵀ) E) 0

omit [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] in
theorem binary_connection (Q : Matrix V (J ⊕ J) ℤ)
    (P : Matrix L (J ⊕ J) ℤ) (hP : Binary P)
    (hQ : ∀ v, Q v = 0 ∨ ∃ i, Q v = Pi.single i 1) : Binary (Q * Pᵀ) := by
  intro v j
  change Bit (Q v ⬝ᵥ P j)
  rcases hQ v with hh | hh
  · rw [hh,zero_dotProduct];exact .inl rfl
  · obtain ⟨i,hh⟩ := hh
    rw [hh,single_dotProduct,one_mul];exact hP _ _

omit [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq J] in
theorem gadget_graph {X : Matrix V V ℤ} {E : Matrix V J ℤ} {T : Matrix L L ℤ}
    {P : Matrix L (J ⊕ J) ℤ} {D : Matrix V L ℤ}
    (hx : Adjacency X) (he : Binary E) (ht : Binary T) (hd : Binary D)
    (h₁ : Binary (sideC E * Pᵀ)) (h₂ : Binary (sideD E * Pᵀ)) :
    Adjacency (gadget X E T P D) :=
  (hx.grow (adjacency_zero.grow adjacency_zero ht) (h₂.cols hd)).grow
    adjacency_zero ((h₁.cols binary_zero).block he binary_one binary_zero)

omit [Fintype V] [DecidableEq V] [DecidableEq L] in
theorem side_gram {P : Matrix L (J ⊕ J) ℤ} (hp : Pᵀ * P = 1) (E : Matrix V J ℤ) :
    sideC E * Pᵀ * (sideC E * Pᵀ)ᵀ = E*Eᵀ := by
  rw [transpose_mul,transpose_transpose,← Matrix.mul_assoc,Matrix.mul_assoc _ Pᵀ,
    hp,Matrix.mul_one,sideC,transpose_fromCols,fromCols_mul_fromRows,Matrix.zero_mul,add_zero]

omit [Fintype V] [DecidableEq V] [DecidableEq J] [DecidableEq L] in
theorem interaction {D : Matrix V L ℤ} {R : Matrix L (J ⊕ J) ℤ} {C F : Matrix V J ℤ}
    (h : D * R = fromCols C F) (E : Matrix V J ℤ) (s : ℤ) :
    D * R * (s • sideD E - sideC E)ᵀ = -((C-s • F)*Eᵀ) := by
  rw [h,transpose_sub,transpose_smul,Matrix.mul_sub,Matrix.mul_smul,
    sideD,sideC,transpose_fromCols,transpose_fromCols,
    fromCols_mul_fromRows,fromCols_mul_fromRows,transpose_zero,
    Matrix.mul_zero,Matrix.mul_zero,zero_add,add_zero,
    Matrix.sub_mul,Matrix.smul_mul,neg_sub]

end Border
end ConnectedDS
