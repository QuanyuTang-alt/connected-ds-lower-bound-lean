module

public import ConnectedDS.GadgetValue
public import ConnectedDS.GraphSigns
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
open BinaryWeights
variable {I J L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {X : Matrix I I ℤ} {C D : Matrix (I ⊕ J) J ℤ}

@[expose] def encoded (X : Matrix I I ℤ)
    (Y : Encoder (I ⊕ J) (J ⊕ J) L (fromCols C D)) :=
  gadget (retained X J) (anchor I J) Y.T Y.P Y.D

omit [Fintype I] [DecidableEq I] in
theorem encoded_graph (hx : Adjacency X)
    (Y : Encoder (I ⊕ J) (J ⊕ J) L (fromCols C D)) : Adjacency (encoded X Y) := by
  apply gadget_graph (hx.grow adjacency_zero binary_zero) (binary_zero.rows binary_one)
    Y.binaryT Y.binaryD
  · apply binary_connection _ _ Y.binaryP
    rintro (i|j)
    · left;funext a;cases a <;> rfl
    · right
      refine ⟨Sum.inl j,?_⟩
      funext a
      cases a <;> simp [sideC,Pi.single_apply,Matrix.one_apply,eq_comm]
  · apply binary_connection _ _ Y.binaryP
    rintro (i|j)
    · left;funext a;cases a <;> rfl
    · right
      refine ⟨Sum.inr j,?_⟩
      funext a
      cases a <;> simp [sideD,Pi.single_apply,Matrix.one_apply,eq_comm]

omit [Fintype I] [DecidableEq I] in
theorem encoded_induces (X : Matrix I I ℤ)
    (Y : Encoder (I ⊕ J) (J ⊕ J) L (fromCols C D)) : Induces X (encoded X Y) :=
  ⟨Sum.inl ∘ Sum.inl ∘ Sum.inl,
    Sum.inl_injective.comp (Sum.inl_injective.comp Sum.inl_injective),fun _ _ => rfl⟩

theorem encoded_units
    (hp : |(patch (signed 1 X) (C-D)).det| = 1)
    (hm : |(patch (signed (-1) X) (C+D)).det| = 1)
    (Y : Encoder (I ⊕ J) (J ⊕ J) L (fromCols C D)) : Units (encoded X Y) := by
  intro s hs
  rw [encoded,patch_value X C D Y hs]
  rcases sign_cases hs with rfl | rfl
  · rw [one_smul,hp]
  · rw [neg_one_smul,sub_neg_eq_add,hm]

@[expose] def extra (a b : ℕ) := (2*(a+2)) * (2 + 8*(3*b+1))

omit [DecidableEq I] [DecidableEq J] [DecidableEq L] in
theorem encoded_size {a b : ℕ} (hj : Fintype.card J = 2*(a+2))
    (hl : Fintype.card L = (3*b+1)*Fintype.card (J ⊕ J)) :
    Fintype.card (Vertex (I ⊕ J) L J) = Fintype.card I + extra a b := by
  simp only [Vertex,extra,Fintype.card_sum,hl,hj]
  ring

end Border
end ConnectedDS
