module

public import ConnectedDS.Letters
import Mathlib.Tactic.NormNum

public section
open Matrix
namespace ConnectedDS.QuaternionWord

/-- Vanishing of all coordinates modulo five. -/
@[expose] def Blank (x : Vec) := ∀ i, (5 : ℤ) ∣ x i

variable {x y : Vec}

theorem Blank.sub (h : Blank x) (g : Blank y) : Blank (x-y) :=
  fun i => dvd_sub (h i) (g i)

theorem Blank.apply (h : Blank x) (A : M) : Blank (A *ᵥ x) :=
  fun i => Finset.dvd_sum (s := Finset.univ) fun j _ => dvd_mul_of_dvd_right (h j) (A i j)

theorem Blank.reflect {A : M} {a : ℤ} (hA : Aᵀ * A = a • (1 : M))
    (ha : a = 8 ∨ a = 16) (h : Blank (A *ᵥ x)) : Blank x := by
  have hh := h.apply Aᵀ
  rw [mulVec_mulVec, hA, smul_mulVec, one_mulVec] at hh
  intro i
  have hl : (5 : ℤ) ∣ a * x i := hh i
  rcases ha with rfl | rfl <;> omega

theorem Blank.conjugate (a : Bool) (x : Vec) :
    Blank ((letter a)ᵀ *ᵥ (letter a *ᵥ x)) := by
  rw [mulVec_mulVec, gram, smul_mulVec, one_mulVec]
  exact fun i => dvd_mul_right 5 (x i)

theorem blank_of_both {a b : Bool} (ha : Blank ((letter a)ᵀ *ᵥ x))
    (hb : Blank (letter b *ᵥ x)) : Blank x := by
  have hd := ha.sub hb
  rw [← sub_mulVec] at hd
  exact Blank.reflect (mixed a b) (by split <;> simp) hd

theorem read_bit {a b : Bool} (ha : Blank ((letter a)ᵀ *ᵥ x))
    (hb : Blank ((letter b)ᵀ *ᵥ x)) (hn : ¬Blank x) : a = b := by
  by_contra h
  have hd := ha.sub hb
  rw [← sub_mulVec] at hd
  exact hn (Blank.reflect (different h) (Or.inl rfl) hd)

theorem letter_injective (a : Bool) : Function.Injective (fun x => letter a *ᵥ x) := by
  intro x y h
  have he := congrArg ((letter a)ᵀ *ᵥ ·) h
  simp only [mulVec_mulVec, gram, smul_mulVec, one_mulVec] at he
  funext i
  have hl : 5 * x i = 5 * y i := congrFun he i
  omega

end ConnectedDS.QuaternionWord
