module

public import ConnectedDS.ChainFixed
public import ConnectedDS.ChainResponse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Filter
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Scheme
open Fixed Links QuaternionWord
variable {S : Scheme} {r : ℕ}

theorem layer_even (v : Fin r → Fin (2^S.j)) (i : Fin r) :
    layerLink v ⟨2*i.val,by omega⟩ = symbol (v i) := by
  simp [layerLink]

theorem layer_odd (v : Fin r → Fin (2^S.j)) (i : Fin r) :
    layerLink v ⟨2*i.val+1,by omega⟩ = 1 := by
  simp [layerLink]

theorem chain_entry (h : 1024 ≤ S.g) (v : Fin r → Fin (2^S.j))
    (i j : Fin r) (x y : Side) :
    (if i = j then (S.chainArray h).form (v i) x y else 0) +
      (if endpoint (i,x) = endpoint (j,y) then 1 else 0) =
      (chain v).adj (unroll r (i,x)) (unroll r (j,y)) := by
  cases x <;> cases y <;>
    simp only [chain_form_ll,chain_form_rr,chain_form_rl,chain_form_lr,
      endpoint,Sum.elim_inl,Sum.elim_inr,Prod.mk.injEq,after_eq,before_eq,
      after_before,before_after,unroll_left,unroll_right,Strip.adj,Matrix.of_apply,
      chain,layerData,layer_even v,layer_odd v,Matrix.one_apply,Fin.ext_iff,
      PathPoly.diagonal,PathPoly.weight,L,Int.cast_add,Int.cast_mul,Int.cast_pow,
      Int.cast_ofNat,Int.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  all_goals by_cases ht : i = j
  all_goals try subst j
  all_goals split_ifs <;> first | ring1 | omega

end Scheme
end ConnectedDS
