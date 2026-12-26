module

public import ConnectedDS.Replica
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Filter Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

open Cells
namespace Scheme
variable {S : Scheme} {K R D W : Type} {d : ℕ}

open PathPoly QuaternionWord Multiplex
variable [Fintype K] [DecidableEq K]
set_option linter.unusedSectionVars false

@[expose] def pathProd (S : Scheme) (a : S.Tape K) (e : Replica K) (t : ℝ) :=
  ev t (pathFactor (Word.rows (S.read a e.1.1)) e.1.2 * pathPad S.n e.1.2)

@[expose] def chainProd (S : Scheme) (_ : K) (t : ℝ) := ev t (Q S.j S.r ^ 4 * U^(24*S.r))

@[expose] def maskPad (S : Scheme) (K : Type) [Fintype K] (t : ℝ) :=
  (∏ e : Replica K, ev t (pathPad S.n e.1.2)) * (∏ k : K, S.chainProd k t)

theorem replica_sig (a : S.Tape K) (t : ℝ) :
    (∏ e : Replica K, S.pathProd a e t) =
    (S.signature (Fintype.card K) (S.read a)).eval t * ∏ e : Replica K, ev t (pathPad S.n e.1.2) := by
  simp only [pathProd,map_mul]
  rw [prod_mul_distrib]
  congr 1
  rw [signature,Multiplex.code,Polynomial.eval_prod,Fintype.prod_sigma]
  apply prod_congr rfl
  intro i _
  dsimp only
  rw [prod_const,card_univ,Fintype.card_fin,Polynomial.eval_pow]
  rfl

theorem product_formula (a : S.Tape K) (t : ℝ) :
    ((∏ e, S.pathProd a e) * (∏ k : K, S.chainProd k)) t =
      (S.signature (Fintype.card K) (S.read a)).eval t * S.maskPad K t := by
  rw [Pi.mul_apply,Finset.prod_apply,Finset.prod_apply,replica_sig,mul_assoc];rfl

@[expose] def pathResp (S : Scheme) (h : 1024 ≤ S.g) (a : S.Tape K)
    (e : Replica K) (t : ℝ) (k : K) :=
  S.pathGain h (S.read a e.1.1) e.1.2 t * ind (exposeMark e = some k)

@[expose] def chainResp (S : Scheme) (h : 1024 ≤ S.g) (ν : Index)
    (a : S.Tape K) (k : K) (t : ℝ) (l : K) :=
  S.chainGain h (S.read a (k,true)) ν t * ind (some k = some l)

theorem replica_sum (h : 1024 ≤ S.g) (a : S.Tape K) (i : Track K) (t : ℝ) (k : K) :
    (∑ w : Fin (copies (Fintype.card K) i), S.pathResp h a ⟨i,w⟩ t k) =
      S.pathGain h (S.read a i.1) i.2 t * ind (i.1 = (k,false)) := by
  let z : Fin (copies (Fintype.card K) i) := ⟨0,copies_pos _ _⟩
  rw [sum_eq_single_of_mem z (mem_univ _)]
  · rcases i with ⟨⟨l,b⟩,c⟩
    cases b <;> by_cases he : l = k <;> simp [pathResp,exposeMark,z,he]
  · intro w _ hw
    have he : w.val ≠ 0 := fun h => hw (Fin.ext h)
    simp [pathResp,exposeMark,he]

theorem path_sum (h : 1024 ≤ S.g) (a : S.Tape K) (t : ℝ) (k : K) :
    (∑ e, S.pathResp h a e) t k =
      S.pathGain h (S.read a (k,false)) false t + S.pathGain h (S.read a (k,false)) true t := by
  rw [Finset.sum_apply,Finset.sum_apply,Fintype.sum_sigma]
  simp only [replica_sum h a _ t k]
  rw [Fintype.sum_prod_type,sum_eq_single_of_mem (k,false) (mem_univ _)]
  · simp [add_comm]
  · intro i _ hi;simp [hi]

theorem chain_sum (h : 1024 ≤ S.g) (ν : Index) (a : S.Tape K) (t : ℝ) (k : K) :
    (∑ l, S.chainResp h ν a l) t k = S.chainGain h (S.read a (k,true)) ν t := by
  rw [Finset.sum_apply,Finset.sum_apply,sum_eq_single_of_mem k (mem_univ _)]
  · simp [chainResp]
  · intro l _ hl;simp [chainResp,hl]

end Scheme
end ConnectedDS
