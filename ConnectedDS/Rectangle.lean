module

public import ConnectedDS.Weighing
public import ConnectedDS.Coding
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

/-- A collection of signed column types for each symbol, with
a weighing matrix of the prescribed weight for each type. -/
structure Rectangle (g d : ℕ) (I C : Type) where
  weight : Fin g → C → ℕ
  sign : Fin g → I → C → ℝ
  signed : ∀ v i c, SignValue (sign v i c)
  matrix : ∀ v c, Weighing (Fin d) (weight v c)

namespace Rectangle
variable {g d B : ℕ} {I C : Type} [Fintype C]

abbrev Rows (d g : ℕ) (I : Type) := (Fin d × Fin g) × I
abbrev Cols (d g : ℕ) (C : Type) := Fin g × C × Fin d

@[expose] def form (R : Rectangle g d I C) (v : Fin g) (i j : I) :=
  ∑ c, R.sign v i c * R.sign v j c * (R.weight v c : ℝ)

@[expose] def block (R : Rectangle g d I C) (u : Word g d B) (b : Fin B) :
    Matrix (Rows d g I) (Cols d g C) ℝ := Matrix.of fun x y =>
  if u b x.1.1 x.1.2 = y.1 then
    R.sign y.1 x.2 y.2.1 * (R.matrix y.1 y.2.1).mat x.1.1 y.2.2 else 0

omit [Fintype C] in
theorem array_signed (R : Rectangle g d I C) {u : Word g d B} {b : Fin B}
    (x : Rows d g I) (y : Cols d g C) : SignValue (R.block u b x y) := by
  rw [block,of_apply]
  split
  · exact (R.signed _ _ _).mul ((R.matrix _ _).signed _ _)
  · exact SignValue.zero

omit [Fintype C] in
theorem inner (R : Rectangle g d I C) (v : Fin g) (c : C) (i j : I) (a b : Fin d) :
    (∑ k, R.sign v i c * (R.matrix v c).mat a k *
      (R.sign v j c * (R.matrix v c).mat b k)) =
      if a = b then R.sign v i c * R.sign v j c * (R.weight v c : ℝ) else 0 := by
  let M := (R.matrix v c).mat
  have he : M * Mᵀ = (R.weight v c : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) :=
    (R.matrix v c).rows
  calc
    _ = R.sign v i c * R.sign v j c * (M * Mᵀ) a b := by
      rw [Matrix.mul_apply,mul_sum]
      apply sum_congr rfl
      intro k _
      simp only [M,transpose_apply]
      ring
    _ = _ := by rw [he];by_cases h : a = b <;> simp [h]

theorem block_gram (R : Rectangle g d I C) (u : Word g d B) (b : Fin B)
    (x y : Rows d g I) :
    (R.block u b * (R.block u b)ᵀ) x y =
      if x.1 = y.1 then R.form (u b x.1.1 x.1.2) x.2 y.2 else 0 := by
  rcases x with ⟨⟨a,v⟩,i⟩
  rcases y with ⟨⟨a',v'⟩,j⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type,sum_eq_single_of_mem (u b a v) (mem_univ _)]
  · rw [Fintype.sum_prod_type]
    by_cases h : u b a' v' = u b a v
    · simp only [block,transpose_apply,of_apply,h,↓reduceIte,inner]
      by_cases e : a = a'
      · subst a'
        obtain rfl := (u b a).injective h
        simp [form]
      · simp [e]
    · have hn : (a,v) ≠ (a',v') := by rintro he;cases he;exact h rfl
      simp [block,h,hn]
  · intro z _ hz
    simp [block,Ne.symm hz]

end Rectangle
end ConnectedDS
