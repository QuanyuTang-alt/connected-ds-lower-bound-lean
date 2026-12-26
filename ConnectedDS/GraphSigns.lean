module

public import ConnectedDS.Adjacency
public import ConnectedDS.LeafRemoval
public import ConnectedDS.ModularBorder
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
variable {I J K : Type} [Fintype I] [DecidableEq I] {X : Matrix I I ℤ}

/-- The original graph occurs as a principal submatrix. -/
@[expose] def Induces (X : Matrix I I ℤ) (Y : Matrix J J ℤ) :=
  ∃ f : I → J, Function.Injective f ∧ ∀ i j, Y (f i) (f j) = X i j

omit [Fintype I] [DecidableEq I] in
theorem Induces.refl (X : Matrix I I ℤ) : Induces X X :=
  ⟨id,Function.injective_id,fun _ _ => rfl⟩

omit [Fintype I] [DecidableEq I] in
theorem Induces.trans {Y : Matrix J J ℤ} {Z : Matrix K K ℤ}
    (h : Induces X Y) (g : Induces Y Z) : Induces X Z := by
  obtain ⟨e,he,ha⟩ := h
  obtain ⟨f,hf,hb⟩ := g
  exact ⟨f ∘ e,hf.comp he,fun i j => (hb _ _).trans (ha i j)⟩

omit [Fintype I] [DecidableEq I] in
theorem induces_grow (X : Matrix I I ℤ) (E : Matrix I J ℤ) (D : Matrix J J ℤ) :
    Induces X (grow X E D) := ⟨Sum.inl,Sum.inl_injective,fun _ _ => rfl⟩

@[expose] def Units (X : Matrix I I ℤ) := ∀ s : ℤ, s*s = 1 → |(signed s X).det| = 1
@[expose] def Limits (X : Matrix I I ℤ) (a : ℕ) :=
  ∀ s : ℤ, s*s = 1 → MaxNull (signed s X) a

theorem sign_cases {s : ℤ} (hs : s*s = 1) : s = 1 ∨ s = -1 :=
  sq_eq_one_iff.mp (by rw [sq,hs])

omit [Fintype I] in
theorem sign_symm (h : Adjacency X) (s : ℤ) : (signed s X)ᵀ = signed s X := by
  rw [signed,transpose_add,transpose_one,transpose_smul,h.symm]

omit [Fintype I] in
theorem sign_bound (h : Adjacency X) {s : ℤ} (hs : s*s = 1) : Bounded (signed s X) 1 := by
  intro i j
  simp only [signed,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  by_cases he : i = j
  · simp [he,h.diag]
  rcases h.bits i j with hx | hx <;> rcases sign_cases hs with rfl | rfl <;> simp [he,hx]

omit [Fintype I] in
theorem signed_mod_two {s : ℤ} (hs : s*s = 1) (X : Matrix I I ℤ) :
    reduceM 2 (signed s X) = reduceM 2 (signed 1 X) := by
  have h : (s : ZMod 2) = 1 := by rcases sign_cases hs with rfl | rfl <;> decide
  ext i j
  simp only [signed,reduceM,Matrix.map_apply,Int.coe_castRingHom,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,Int.cast_add,Int.cast_mul,h,Int.cast_one]

theorem odd_test : Odd (modulus X) ↔ nullity (reduceM 2 X) = 0 := by
  rw [modulus_odd,null_det,reduce_det,Ne,ZMod.intCast_eq_zero_iff_even,Int.not_even_iff_odd]

end Border
end ConnectedDS
