module

public import ConnectedDS.ArmFork
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Reader

namespace Arms

set_option linter.unusedSectionVars false

open Border

variable {V W U K : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K]

variable {A B : Matrix V V ℤ} {Z Y : Matrix V K ℤ}

abbrev Triple (K : Type) := (K ⊕ K) ⊕ K
abbrev Tips (K : Type) := Triple K ⊕ (K ⊕ K)
abbrev Wing (V K : Type) := V ⊕ Tips K
abbrev Core (V K : Type) := Wing V K ⊕ K

/-- Summing each fibre of the five distinguished vertices detects any collision. -/
@[expose] def collect (f : Tips K → V) (i : K) : V → ℤ :=
  point (f (.inl (.inl (.inl i)))) + point (f (.inl (.inl (.inr i)))) +
  point (f (.inl (.inr i))) + point (f (.inr (.inl i))) + point (f (.inr (.inr i)))

@[expose] def total (f : Tips K → V) := ∑ t, point (f t)

theorem sum_collect (f : Tips K → V) : ∑ i, collect f i = total f := by
  simp only [total,collect,Fintype.sum_sum_type,sum_add_distrib]
  simp only [add_assoc]

theorem collision {I : Type} [Fintype I] [DecidableEq I] (f : I → V)
    (h : (∑ t, point (f t)) ⬝ᵥ (∑ t, point (f t)) = (Fintype.card I:ℤ)) :
    Function.Injective f := by
  let val (i j : I) := point (f i) ⬝ᵥ point (f j) - if i=j then 1 else 0
  have hv (i j : I) : 0 ≤ val i j := by
    by_cases hi : i=j
    · subst j;simp [val]
    simpa [val,hi] using point_ge (f i) (f j)
  have hs : ∑ i, ∑ j, val i j = 0 := by
    rw [sum_dotProduct] at h
    simp only [dotProduct_sum] at h
    simp [val,sum_sub_distrib,← h]
  have hh := (sum_eq_zero_iff_of_nonneg
    (fun i _ => sum_nonneg (fun j _ => hv i j))).mp hs
  intro i j e
  by_contra he
  have hz := (sum_eq_zero_iff_of_nonneg (fun j _ => hv i j)).mp (hh i (mem_univ _)) j (mem_univ _)
  simp [val,he,e] at hz

theorem collect_injective (f : Tips K → V)
    (h : ∀ i j, collect f i ⬝ᵥ collect f j = if i=j then 5 else 0) : Function.Injective f := by
  apply collision
  change total f ⬝ᵥ total f = _
  rw [← sum_collect,sum_dotProduct]
  simp [dotProduct_sum,h,Tips,Triple]
  ring

@[expose] def combined (A : Matrix V V ℤ) (Z : Matrix V K ℤ) :=
  Z + (A*Z) + center A Z

theorem Jets.gram (h : Jets A Z) :
    (combined A Z)ᵀ * combined A Z = 5 • (1 : Matrix K K ℤ) := by
  have hyz := congrArg transpose h.zy
  have hwz := congrArg transpose h.zw
  have hwy := congrArg transpose h.yw
  rw [transpose_mul,transpose_transpose,transpose_zero] at hyz hwz hwy
  simp only [combined,transpose_add,Matrix.add_mul,Matrix.mul_add,
    h.zz,h.zy,h.yy,h.zw,h.yw,h.ww,hyz,hwz,hwy,add_zero,zero_add]
  ext i j
  simp [two_smul]
  ring

abbrev Branches (A : Matrix V V ℤ) (Z : Matrix V K ℤ) :=
  ∀ i : K, Branch A (Z.col i) ((A*Z).col i) ((center A Z).col i)

namespace Branches
variable (f : Branches A Z)

@[expose] def tip : Tips K → V :=
  Sum.elim (Sum.elim (Sum.elim (fun i => (f i).d) (fun i => (f i).b)) (fun i => (f i).a))
    (Sum.elim (fun i => (f i).u) (fun i => (f i).r))

theorem col (i : K) : collect (tip f) i = (combined A Z).col i := by
  have hs : (combined A Z).col i = Z.col i + (A*Z).col i + (center A Z).col i := rfl
  simp only [hs,(f i).start,(f i).middle,(f i).final]
  simp only [collect,tip,Sum.elim_inl,Sum.elim_inr]
  ac_rfl

theorem inj (h : Jets A Z) : Function.Injective (tip f) := by
  apply collect_injective
  intro i j
  rw [col,col]
  change ((combined A Z)ᵀ * combined A Z) i j = _
  rw [h.gram]
  by_cases hi : i=j <;> simp [hi]

theorem end_zero (h : Jets A Z) (i j : K) : A (f i).d (f j).d = 0 := by
  have ht : ((center A Z).col i) ⬝ᵥ ((A*center A Z).col j) = 0 := by
    change ((center A Z)ᵀ * (A * center A Z)) i j = 0
    rw [h.we];rfl
  rwa [Matrix.col_mul_eq_mulVec_col,(f i).final,(f j).final,left,coord_point] at ht

end Branches

end Arms

end Reader
end ConnectedDS
