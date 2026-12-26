module

public import ConnectedDS.BinaryWeights
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace BinaryWeights
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] {b : ℕ}

omit [DecidableEq I] in
theorem dot_append (x y : I → ℤ) (z t : J → ℤ) :
    Sum.elim x z ⬝ᵥ Sum.elim y t = x ⬝ᵥ y + z ⬝ᵥ t := by
  simp [dotProduct,Fintype.sum_sum_type]

theorem split_digit (x : ℤ) (hx : |x| < 2^(b+1)) :
    ∃ (y : ℤ) (d : Fin 3 → ℤ), |y| < 2^b ∧ (∀ j, Bit (d j)) ∧
      y + d ⬝ᵥ suffix (2^b) = x := by
  rw [abs_lt,pow_succ] at hx
  have hp : 0 < (2:ℤ)^b := by positivity
  by_cases hh : |x| < 2^b
  · exact ⟨x,0,hh,fun _ => Or.inl rfl,by simp⟩
  rw [abs_lt] at hh
  by_cases he : 0 ≤ x
  · refine ⟨x-2^b,![0,1,0],by rw [abs_lt];omega,?_,?_⟩
    · intro j;fin_cases j <;> simp [Bit]
    · simp [suffix,dotProduct,Fin.sum_univ_succ]
  · refine ⟨x+2^b,![1,0,0],by rw [abs_lt];omega,?_,?_⟩
    · intro j;fin_cases j <;> simp [Bit]
    · simp [suffix,dotProduct,Fin.sum_univ_succ]

@[expose] def System.next (S : System b I) : System (b+1) (I ⊕ Fin 3) where
  mat := fromBlocks S.mat 0 (below S.w) stage
  binary := by
    rintro (i|i) (j|j)
    · exact S.binary i j
    · exact .inl rfl
    · simp only [fromBlocks_apply₂₁,below,of_apply]
      split
      · exact S.bits j
      · exact .inl rfl
    · exact stage_bits i j
  unit := by rw [det_fromBlocks_zero₁₂,S.unit,stage_unit,mul_one]
  p := Sum.inl S.p
  r := Sum.elim S.r (suffix (2^b))
  action := by
    rw [fromBlocks_mulVec,zero_mulVec,add_zero]
    change Sum.elim (S.mat *ᵥ S.r) (below S.w *ᵥ S.r + stage *ᵥ suffix (2^b)) = _
    rw [← S.high,suffix_action,S.action]
    funext i; cases i <;> simp [Pi.single_apply]
  w := Sum.elim 0 ![0,1,1]
  bits := by
    rintro (i|i)
    · exact .inl rfl
    · fin_cases i <;> simp [Bit]
  high := by rw [dot_append,zero_dotProduct];simp [dotProduct,suffix,pow_succ,Fin.sum_univ_succ];ring
  cover := by
    intro x hx
    obtain ⟨y,d,hy,hd,hv⟩ := split_digit x hx
    obtain ⟨z,hz,ht⟩ := S.cover y hy
    exact ⟨Sum.elim z d,by rintro (i|i);exact hz i;exact hd i,by rw [dot_append,ht,hv]⟩

theorem exists_system (b : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J),
      Fintype.card J = 3*b+1 ∧ Nonempty (System b J) := by
  induction b with
  | zero => exact ⟨Unit,inferInstance,inferInstance,by simp,⟨seed⟩⟩
  | succ b ih =>
    obtain ⟨J,fj,dj,hj,⟨S⟩⟩ := ih
    let _ := fj
    let _ := dj
    exact ⟨J ⊕ Fin 3,inferInstance,inferInstance,by simp [hj];omega,⟨S.next⟩⟩

end BinaryWeights
end ConnectedDS
