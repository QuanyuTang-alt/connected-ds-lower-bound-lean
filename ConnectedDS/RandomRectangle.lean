module

public import ConnectedDS.RareFree
public import ConnectedDS.BadPrimes
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Module Function
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Chance
open Walks Krylov
variable {I J F : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Field F] {n L : ℕ}

@[expose] def flipArray (I J D : Type) : (I → J → D) ≃ (J → I → D) where
  toFun f j i := f i j
  invFun f i j := f j i
  left_inv _ := rfl
  right_inv _ := rfl

@[expose] def misses (F : Type) [Field F] (k : I) (A : I → J → Bool) :=
  ∃ x : I → F, x k ≠ 0 ∧ ∀ j : J, ∑ i, digit F (A i j) * x i = 0

theorem pivot_miss (F : Type) [Field F] (k : I)
    (h : n+Fintype.card I ≤ Fintype.card J) : Rare (misses (J := J) F k) n := by
  apply rare_update k
  intro A
  let B : Matrix I J F := of fun i j => if i = k then 0 else digit F (A i j)
  let V := LinearMap.ker B.mulVecLin
  have hr : n ≤ finrank F V := by
    have hh := B.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_range_mulVecLin,finrank_pi] at hh
    have := B.rank_le_card_height
    unfold V
    omega
  apply (rare_orthogonal V).mono _ hr
  rintro y ⟨x,hx,he⟩ w hw
  let C : Matrix J I F := of fun j i => digit F (update A k y i j)
  have hc : C *ᵥ x = 0 := funext he
  have hz := congrArg (fun u => w ⬝ᵥ u) hc
  rw [dotProduct_mulVec,← mulVec_transpose,dotProduct_zero,dotProduct] at hz
  have hi (i : I) (_ : i ∈ univ) (hn : i ≠ k) : (Cᵀ *ᵥ w) i * x i = 0 := by
    have he' : (Cᵀ *ᵥ w) i = (B *ᵥ w) i := by
      simp only [mulVec,dotProduct,C,transpose_apply,of_apply,B,ite_eq_right hn,update_of_ne hn]
    rw [he',show B *ᵥ w = 0 from hw,Pi.zero_apply,zero_mul]
  rw [sum_eq_single_of_mem k (mem_univ _) hi] at hz
  have hh := (mul_eq_zero.mp hz).resolve_right hx
  rw [dotProduct_comm]
  simpa only [C,mulVec,dotProduct,transpose_apply,of_apply,update_self,bits,Function.comp_apply] using hh

theorem rare_full (F : Type) [Field F] (hi : Fintype.card I ≤ 2^L)
    (h : n+L+Fintype.card I ≤ Fintype.card J) :
    Rare (fun A : J → I → Bool => ¬Full F (cols ℤ A)) n := by
  rw [← rare_iff_equiv (flipArray I J Bool)]
  refine rare_cover univ (by rw [card_univ];exact hi) (misses F) ?_
    (fun k _ => pivot_miss F k h)
  intro A hn
  unfold Full at hn
  push Not at hn
  obtain ⟨x,hx,hne⟩ := hn
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  refine ⟨i,mem_univ _,x,hi,fun j => ?_⟩
  have hh := hx j
  rw [cols,lift_bits] at hh
  exact hh

end Chance
end ConnectedDS
