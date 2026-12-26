module

public import ConnectedDS.ReplicaForm
public import ConnectedDS.LayoutPerformance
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

@[expose] def prodFun (S : Scheme) (a : S.Tape K) :=
  (∏ e, S.pathProd a e) * (∏ k : K, S.chainProd k)

@[expose] def gainFun (S : Scheme) (h : 1024 ≤ S.g) (ν : Index) (a : S.Tape K) :=
  (∑ e, S.pathResp h a e) + (∑ k, S.chainResp h ν a k)

theorem gainFun_write (h : 1024 ≤ S.g) (hn : 2 ≤ S.n) (hr : 0 < S.r)
    (V : S.Values) (v : K → S.Outcome V) :
    ∀ᶠ t in atTop, S.gainFun h V.coord (S.write V v) t = ((S.law V).subst v).value t := by
  have hh := eventually_all.mpr (fun k : K => retained_gain h hn hr V (v k).1 (v k).2)
  filter_upwards [hh] with t ht
  funext k
  rw [gainFun,Pi.add_apply,Pi.add_apply,path_sum,chain_sum]
  exact ht k

theorem encodes_of_excites [Fintype R] [dr : DecidableEq R] (h : 1024 ≤ S.g)
    (hb : 2 ≤ S.B) (hn : 2 ≤ S.n) (hr : 0 < S.r) (V : S.Values)
    (P : Layout S.B S.d S.g (K × Bool) K R)
    (hx : ∀ a : S.Tape K, P.Excites a (S.prodFun a) (S.gainFun h V.coord a)) :
    Encodes (P.board hb) V := by
  cases Subsingleton.elim (Classical.typeDecidableEq R) dr
  have ha (a : S.Tape K) : Performs ((P.board hb).component a) (P.board hb).probes
      (S.prodFun a) (S.gainFun h V.coord a) := hx a
  unfold Performs at ha
  refine ⟨h,hn,?_,?_⟩
  · intro a b
    filter_upwards [ha a,ha b] with t ht ht'
    rw [ht.1,ht'.1,prodFun,prodFun,product_formula,product_formula]
    ring
  · intro v
    unfold Emits
    filter_upwards [ha (S.write V v),gainFun_write h hn hr V v] with t ht ht'
    exact ht.2.trans (congrArg Matrix.diagonal ht')

theorem scales (_h : 1024 ≤ S.g) (hb : 2 ≤ S.B) : 2 ≤ S.n ∧ 0 < S.r := by
  have hr : 0 < S.r := Nat.mul_pos S.q_pos (by omega)
  rw [S.n_eq]
  omega

end Scheme
end ConnectedDS
