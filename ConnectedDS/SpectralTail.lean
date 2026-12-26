module

public import ConnectedDS.Truncate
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

variable {U K L : Type} [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K]
    [Fintype L] [DecidableEq L] {p : L × K → ℕ} {α : L × K → ℝ}
    {f f' : L × K → U} {v : K → U} {n P b D g W : ℝ} {o : L}

variable {T R ρ η τ κ d : ℝ}

open Polynomial
variable {A B : Probe U K n T} {i j : K} {m r : ℕ} {t : ℝ}

theorem ratio_sum (a t : ℝ) (ht : 0 < t) (h : t ≠ a) (m : ℕ) :
    t/(t-a) = (∑ d ∈ range (m+1), (a/t)^d) + (a/t)^(m+1)*(t/(t-a)) := by
  have hs := geom_sum_mul (a/t) (m+1)
  have hd := sub_ne_zero.mpr h
  have hu : t/(t-a)*(a/t-1) = -1 := by field_simp; ring
  have hn : a/t-1 ≠ 0 := fun hz => by rw [hz,mul_zero] at hu; norm_num at hu
  apply mul_right_cancel₀ hn
  rw [add_mul,mul_assoc,hu,hs]
  ring

namespace Probe

@[expose] def term (A : Probe U K n T) (t : ℝ) (m : ℕ) (i j : K) (k : U) :=
  (A.r.E.val k/t)^(m+1)*(t/(t-A.r.E.val k))*A.r.E.vec k (A.v i)*A.r.E.vec k (A.v j)

@[expose] def tail (A : Probe U K n T) (t : ℝ) (m : ℕ) (i j : K) :=
  ∑ k ∈ univ.erase A.r.o, A.term t m i j k

@[expose] def den (A : Probe U K n T) (t : ℝ) := 1 - A.peak/t

theorem eval_truncation (A : Probe U K n T) (hp : 0 < P) (t : ℝ) (m : ℕ) (i j : K) :
    (A.truncation P m i j).eval (P/t) =
      ∑ k, (∑ d ∈ range (m+1), (A.r.E.val k/t)^d) *
        A.r.E.vec k (A.v i) * A.r.E.vec k (A.v j) := by
  rw [truncation,eval_finsetSum]
  simp only [Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [eval_mul,eval_C,eval_pow,eval_X,moments,submatrix_apply,A.r.E.block_pow,
    Frame.block_apply,Finset.sum_div,Finset.sum_mul]
  apply sum_congr rfl
  intro k _
  rw [div_pow,div_pow]
  field_simp

theorem eval_leading (A : Probe U K n T) (hp : 0 < P) (t : ℝ) (m : ℕ) (i j : K) :
    (A.leading P m i j).eval (P/t) = (A.peak/t)^(m+1)*A.topProd i j := by
  rw [leading,eval_mul,eval_C,eval_pow,eval_X,div_pow,div_pow,div_pow]
  field_simp

theorem eval_den (A : Probe U K n T) (hp : 0 < P) (t : ℝ) :
    (linear (A.peak/P)).eval (P/t) = A.den t := by
  rw [linear,eval_sub,eval_one,eval_mul,eval_C,eval_X,den]
  congr 1
  field_simp

theorem den_top (A : Probe U K n T) (h : Middle n T P t) (m : ℕ) (i j : K) :
    A.den t * A.term t m i j A.r.o = (A.leading P m i j).eval (P/t) := by
  rw [eval_leading A h.pos,term,den,topProd,peak]
  have ht := h.tpos
  have hn := sub_ne_zero.mpr (A.r.regular h A.r.o)
  field_simp

theorem pole_parts (A : Probe U K n T) (h : Middle n T P t) (m : ℕ) (i j : K) :
    A.error t i j + (if i=j then (1:ℝ) else 0) =
      (A.truncation P m i j).eval (P/t) + A.term t m i j A.r.o + A.tail t m i j := by
  rw [error,submatrix_apply,Frame.err,Matrix.sub_apply,Matrix.one_apply]
  simp only [A.inj.eq_iff]
  rw [sub_add_cancel,Matrix.smul_apply,smul_eq_mul,Frame.pole,Frame.block_apply,
    eval_truncation A h.pos,add_assoc,tail,add_sum_erase _ _ (mem_univ _),
    Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  rw [← mul_assoc,← mul_assoc,← div_eq_mul_one_div,ratio_sum _ t h.tpos (A.r.regular h k) m,
    add_mul,add_mul]
  rfl

theorem cleared (A : Probe U K n T) (h : Middle n T P t) (m : ℕ) (i j : K) :
    A.den t * (A.error t i j + (if i=j then (1:ℝ) else 0)) =
      A.den t * ((A.truncation P m i j).eval (P/t) + A.tail t m i j) +
      (A.leading P m i j).eval (P/t) := by
  rw [A.pole_parts h,← A.den_top h]
  ring

theorem raw_err (A B : Probe U K n T) (h : Middle n T P t) (m : ℕ) (i j : K) :
    (A.den t * B.den t)*(A.error t i j - B.error t i j) -
      (A.raw B P m i j).eval (P/t) = (A.den t * B.den t) *
        (A.tail t m i j - B.tail t m i j) := by
  simp only [raw,eval_sub,eval_add,eval_mul,A.eval_den h.pos,B.eval_den h.pos]
  linear_combination B.den t * A.cleared h m i j - A.den t * B.cleared h m i j

end Probe

end Reader
end ConnectedDS
