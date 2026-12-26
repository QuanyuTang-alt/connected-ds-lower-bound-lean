module

public import ConnectedDS.PathLocal
public import ConnectedDS.ChainLocal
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

open Rectangle Links QuaternionWord
variable {I : Type}

@[expose] def firstBlock (S : Scheme) (hb : 2 ≤ S.B) : Fin S.B := ⟨0,by omega⟩
@[expose] def finalBlock (S : Scheme) (hb : 2 ≤ S.B) : Fin S.B := ⟨S.B-1,by omega⟩

@[expose] def portP (S : Scheme) (hb : 2 ≤ S.B) (o : Option K) (cut : Bool)
    (u : S.PathSlot) : Option (Fin S.B × K) :=
  if u.val = cut.toNat then o.map (fun k => (S.firstBlock hb,k)) else none

theorem portP_end (hb : 2 ≤ S.B) (o : Option K) (cut : Bool) {u j k}
    (he : S.portP hb o cut u = some (j,k)) : ∃ e, endAt e j := by
  rw [portP] at he;split at he
  · obtain ⟨z,_,hz⟩ := Option.map_eq_some_iff.mp he
    rw [← (Prod.mk.inj hz).1];exact ⟨false,rfl⟩
  · cases he

@[expose] def portQ (S : Scheme) (hb : 2 ≤ S.B) (k : K) (ν : Index)
    (x : S.QSlot) : Option (Fin S.B × K) :=
  match x.2 with
  | .inl t => if x.1.val = 0 ∧ t = ν then some (S.firstBlock hb,k) else none
  | .inr t => if x.1.val + 1 = S.d*2^S.j ∧ t = 0 then some (S.finalBlock hb,k) else none

theorem portQ_end (hb : 2 ≤ S.B) (k : K) (ν : Index) {u j l}
    (he : S.portQ hb k ν u = some (j,l)) : ∃ e, endAt e j := by
  rw [portQ] at he
  split at he <;> split at he
  · rw [← (Prod.mk.inj (Option.some.inj he)).1];exact ⟨false,rfl⟩
  · cases he
  · rw [← (Prod.mk.inj (Option.some.inj he)).1]
    exact ⟨true,show S.B-1+1 = S.B by omega⟩
  · cases he

theorem portP_eq (hb : 2 ≤ S.B) (o : Option K) (cut : Bool) (x : Fin S.B × S.PathSlot) (k : K) :
    ind (S.portP hb o cut x.2 = some (x.1,k)) =
      PathPoly.start S.steps cut (S.rowP x) * ind (o = some k) := by
  rcases x with ⟨j,u⟩
  have ht : cut.toNat < S.d*S.g+1 := by
    have := Nat.mul_pos S.d_pos S.g_pos
    have hc : cut.toNat ≤ 1 := by cases cut <;> decide
    omega
  have hj : S.firstBlock hb = j ↔ j.val = 0 := by simp [Fin.ext_iff,firstBlock,eq_comm]
  cases o <;> simp only [portP,PathPoly.start,rowP,Equiv.coe_fn_mk,lin_small _ _ ht,ind,
    Option.map_none,Option.map_some] <;> split_ifs <;> first | norm_num;done | grind

theorem ends_left (v : S.Lists) (ν : Index) (u : Fin S.pairs) (t : Index) :
    S.ends v ν (u,.inl t) = ind (u.val = 0 ∧ t = ν) := by
  have he : 2*u.val+1 ≠ 2*S.pairs := by omega
  simp only [ends,Function.comp_apply,Fixed.unroll_left,Strip.ends,Pi.add_apply,Matrix.col,
    Strip.first,Strip.last,transpose_apply,of_apply,he,ite_false,add_zero,Matrix.one_apply,ind]
  split_ifs <;> grind

theorem ends_right (v : S.Lists) (ν : Index) (u : Fin S.pairs) (t : Index) :
    S.ends v ν (u,.inr t) = ind (u.val+1 = S.pairs ∧ t = 0) := by
  have he : 2*u.val+1 ≠ 0 := by omega
  simp only [ends,Function.comp_apply,Fixed.unroll_right,Strip.ends,Pi.add_apply,Matrix.col,
    Strip.first,Strip.last,transpose_apply,of_apply,he,ite_false,zero_add,chain,
    layer_odd (S := S),Matrix.one_apply,ind]
  split_ifs <;> grind

theorem portQ_eq (hb : 2 ≤ S.B) (k : K) (ν : Index) (x : Fin S.B × S.QSlot)
    (v : S.Lists) (l : K) :
    ind (S.portQ hb k ν x.2 = some (x.1,l)) =
      S.ends v ν (S.rowQ x) * ind (some k = some l) := by
  rcases x with ⟨j,u,t|t⟩
  · have hj : S.firstBlock hb = j ↔ j.val = 0 := by simp [Fin.ext_iff,firstBlock,eq_comm]
    simp only [portQ,rowQ,Equiv.coe_fn_mk,ends_left,lin_zero,ind]
    split_ifs <;> first | norm_num;done | grind
  · have hj : S.finalBlock hb = j ↔ j.val + 1 = S.B := by
      simp only [Fin.ext_iff,finalBlock];omega
    simp only [portQ,rowQ,Equiv.coe_fn_mk,ends_right,pairs,lin_last,ind]
    split_ifs <;> first | norm_num;done | grind

@[expose] def designP (S : Scheme) (h : 1024 ≤ S.g) (hb : 2 ≤ S.B)
    (i : I) (o : Option K) (cut : Bool) : Layout.Rect S.B S.d S.g I K S.PathSlot S.PCols where
  addr := S.portP hb o cut
  endpoint := portP_end hb o cut
  entry := S.entryP h i cut
  perm l := headPerm (placePerm i l)
  coord := head_named i
  modes := entryP_modes h i cut

@[expose] def designQ (S : Scheme) (h : 1024 ≤ S.g) (hb : 2 ≤ S.B)
    (i : I) (k : K) (ν : Index) : Layout.Rect S.B S.d S.g I K S.QSlot S.QCols where
  addr := S.portQ hb k ν
  endpoint := portQ_end hb k ν
  entry := S.entryQ h i
  perm l := Equiv.prodCongr (placePerm i l) (Equiv.refl _)
  coord := prod_named i
  modes := entryQ_modes h i

end Scheme
end ConnectedDS
