module

public import ConnectedDS.PrimitiveWord
import Mathlib.Tactic.NormNum

public section
open Matrix
namespace ConnectedDS.QuaternionWord

@[expose] def matrix (s : List Bool) := (s.map letter).prod

@[simp] theorem matrix_nil : matrix [] = (1 : M) := rfl

@[simp] theorem matrix_cons (a : Bool) (s : List Bool) :
    matrix (a :: s) = letter a * matrix s := rfl

theorem matrix_gram (s : List Bool) :
    (matrix s)ᵀ * matrix s = ((5 : ℤ)^s.length) • (1 : M) := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [matrix_cons, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (letter a)ᵀ,
      gram, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, ih, smul_smul,
      List.length_cons, pow_succ']

theorem matrix_gram' (s : List Bool) :
    matrix s * (matrix s)ᵀ = ((5 : ℤ)^s.length) • (1 : M) := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [matrix_cons, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (matrix s),
      ih, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, gram', smul_smul,
      List.length_cons, pow_succ]

@[expose] def read (s : List Bool) := matrix s *ᵥ Pi.single 0 1

theorem read_nil : read [] = Pi.single 0 1 := by rw [read,matrix_nil,one_mulVec]

theorem read_cons (a : Bool) (s : List Bool) : read (a::s) = letter a *ᵥ read s := by
  rw [read, matrix_cons, read, mulVec_mulVec]

theorem nonblank (s : List Bool) : ¬Blank (read s) := by
  induction s with
  | nil =>
    intro h
    have hh := h 0
    rw [read_nil, Pi.single_eq_same] at hh
    exact (by decide : ¬ (5 : ℤ) ∣ 1) hh
  | cons a s ih =>
    rw [read_cons]
    cases s with
    | nil =>
      intro h
      have hh := h 0
      rw [read_nil, mulVec_single_one] at hh
      cases a <;> exact (by decide : ¬ (5 : ℤ) ∣ 1) hh
    | cons b s =>
      rw [read_cons] at ih ⊢
      exact fun h => ih (blank_of_both (Blank.conjugate b _) h)

/-- The nonzero residue of the first column determines the first
letter. Cancellation over the integers then recovers the tail. -/
theorem read_injective {s t : List Bool} (hl : s.length = t.length) (h : read s = read t) :
    s = t := by
  induction s generalizing t with
  | nil => simpa using hl.symm
  | cons a s ih =>
    cases t with
    | nil => simp at hl
    | cons b t =>
      have hx := nonblank (a::s)
      rw [read_cons] at hx
      rw [read_cons,read_cons] at h
      have hh := Blank.conjugate b (read t)
      rw [← h] at hh
      obtain rfl := read_bit (Blank.conjugate a _) hh hx
      rw [ih (by simpa using hl) (letter_injective a h)]

end ConnectedDS.QuaternionWord
