module

public import ConnectedDS.Signal
public import ConnectedDS.EntryBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Real
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Reader

set_option linter.unusedSectionVars false

variable {V J I : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  [Fintype I] [DecidableEq I]

variable {M : Matrix V V ℝ}

variable {U H : Type} [Fintype U] [DecidableEq U] [Fintype H] [DecidableEq H]
    {s : H → ℕ} {B : Matrix U U ℝ} {A : Matrix U H ℝ}

variable {K : Type} [Fintype K] [DecidableEq K] {v : K → U} {t : ℝ} {f : H → K}
    {E : Matrix K K ℝ} {l : H}

structure Signal (s : H → ℕ) (f : H → K) (t : ℝ) (E : Matrix K K ℝ)
    (y : H → ℝ) (z : K → ℝ) : Prop where
  nz : y ≠ 0
  group : z = direct f *ᵥ y
  eq : ∀ i, (t-s i)*t*y i = s i * (z (f i) + (E *ᵥ z) (f i))

theorem transmission {n T P : ℝ} (r : Residual B n T) (h : Middle n T P t)
    (hv : Function.Injective v) (he : EigenAt (join s B (v ∘ f)) t) :
    ∃ y z, Signal s f t ((r.E.err t).submatrix v v) y z := by
  obtain ⟨x,hx,he⟩ := he
  have ht := r.E.solve (r.regular h) (eigen_outer he)
  refine ⟨piece x, direct f *ᵥ piece x,?_,rfl,?_⟩
  · intro hh
    rw [hh,mulVec_zero,mulVec_zero,mulVec_zero,add_zero] at ht
    have hz : exterior x = 0 := (smul_eq_zero.mp ht).resolve_left h.tpos.ne'
    apply hx
    funext w
    rcases w with u|⟨i,j⟩
    · exact congrFun hz u
    have hg := congrFun he (.inr ⟨i,j⟩)
    rw [join,inner_action,hz,hh,dotProduct_zero,Pi.zero_apply,add_zero,Pi.smul_apply,
      smul_eq_mul] at hg
    exact (mul_eq_zero.mp hg.symm).resolve_left h.tpos.ne'
  intro i
  rw [eigen_inner he,ht,Function.comp_apply,Pi.add_apply,direct_pull hv,direct_push]

@[expose] def weight (t : ℝ) (a : ℕ) := 1/(t-a) - 1/t

@[expose] def rest (s : H → ℕ) (f : H → K) (l : H) (t : ℝ) (j : K) :=
  ∑ i ∈ univ.erase l, if j = f i then weight t (s i) else 0

namespace Signal
variable {y : H → ℝ} {z : K → ℝ}
    (q : Signal s f t E y z) (ht : 0 < t) (hs : ∀ i, i ≠ l → t ≠ s i)
include q ht hs

theorem other {i : H} (hi : i ≠ l) :
    y i = weight t (s i) * (z (f i) + (E *ᵥ z) (f i)) := by
  have hd := sub_ne_zero.mpr (hs i hi)
  rw [weight]
  field_simp
  linarith [q.eq i]

theorem split (j : K) :
    z j = (if j = f l then y l else 0) + rest s f l t j * (z j + (E *ᵥ z) j) := by
  have hh := congrFun q.group j
  rw [mulVec,dotProduct,← add_sum_erase univ _ (mem_univ l)] at hh
  refine hh.trans ?_
  rw [rest,sum_mul]
  simp only [direct,of_apply,ite_mul,zero_mul,one_mul]
  congr 1
  apply sum_congr rfl
  intro i hi
  split_ifs with hj
  · rw [hj];exact q.other ht hs (mem_erase.mp hi).1
  rfl

end Signal

end Reader
end ConnectedDS
