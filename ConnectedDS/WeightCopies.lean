module

public import ConnectedDS.WeightSystem
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace BinaryWeights
variable {I J V : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {b : ℕ}

@[expose] def copies (J : Type) [DecidableEq J] (x : I → ℤ) :
    Matrix (I × J) J ℤ :=
  Matrix.of fun y j => if y.2 = j then x y.1 else 0

omit [DecidableEq I] in
theorem times_copies (A : Matrix V (I × J) ℤ) (x : I → ℤ) (v : V) (j : J) :
    (A * copies J x) v j = (fun i => A v (i,j)) ⬝ᵥ x := by
  simp [Matrix.mul_apply,copies,Fintype.sum_prod_type,dotProduct]

omit [DecidableEq I] in
theorem diagonal_copies (A : Matrix I I ℤ) (x : I → ℤ) :
    blockDiagonal (fun _ : J => A) * copies J x = copies J (A *ᵥ x) := by
  ext ⟨i,j⟩ k
  rw [times_copies]
  by_cases h : j = k <;> simp [blockDiagonal_apply,copies,h,mulVec]

theorem unit_copies (p : I) :
    let P := copies J (Pi.single p 1)
    Pᵀ * P = 1 := by
  ext i j
  rw [times_copies]
  simp [copies,dotProduct_single,Matrix.one_apply,eq_comm]

omit [Fintype I] [DecidableEq I] [Fintype J] in
theorem binary_copies (x : I → ℤ) (hx : ∀ i, Bit (x i)) : Binary (copies J x) := by
  intro i j
  simp only [copies,of_apply]
  split
  · exact hx _
  · exact Or.inl rfl

theorem encode (S : System b I) (A : Matrix V J ℤ) (h : ∀ i j, |A i j| < 2^b) :
    ∃ D : Matrix V (I × J) ℤ, Binary D ∧ D * copies J S.r = A := by
  choose d hd hd' using fun i j => S.cover (A i j) (h i j)
  refine ⟨Matrix.of (fun v a => d v a.2 a.1),fun i j => hd _ _ _,?_⟩
  ext v j
  rw [times_copies]
  exact hd' v j

/-- All columns realized by a common binary invertible transform. -/
structure Encoder (V J L : Type) [Fintype L] [DecidableEq L] [DecidableEq J]
    (A : Matrix V J ℤ) where
  T : Matrix L L ℤ
  P : Matrix L J ℤ
  R : Matrix L J ℤ
  D : Matrix V L ℤ
  binaryT : Binary T
  binaryP : Binary P
  binaryD : Binary D
  unit : T.det = 1
  orth : Pᵀ * P = 1
  first : T * R = P
  value : D * R = A

theorem encoder (A : Matrix V J ℤ) (h : ∀ i j, |A i j| < 2^b) :
    ∃ (L : Type) (_ : Fintype L) (_ : DecidableEq L),
      Fintype.card L = (3*b+1) * Fintype.card J ∧ Nonempty (Encoder V J L A) := by
  obtain ⟨U,fu,du,hu,⟨S⟩⟩ := exists_system b
  let _ := fu
  let _ := du
  obtain ⟨D,hD,hD'⟩ := encode S A h
  refine ⟨U × J,inferInstance,inferInstance,by rw [Fintype.card_prod,hu],
    ⟨⟨blockDiagonal (fun _ : J => S.mat),copies J (Pi.single S.p 1),
      copies J S.r,D,?_,?_,hD,?_,unit_copies _,?_,hD'⟩⟩⟩
  · intro i j
    rw [blockDiagonal_apply]
    split
    · exact S.binary _ _
    · exact .inl rfl
  · exact binary_copies _ (fun i => by rw [Pi.single_apply];split <;> simp [Bit])
  · rw [det_blockDiagonal];simp [S.unit]
  · rw [diagonal_copies,S.action]

end BinaryWeights
end ConnectedDS
