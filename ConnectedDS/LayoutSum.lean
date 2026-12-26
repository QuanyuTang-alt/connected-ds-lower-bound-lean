module

public import ConnectedDS.TrackLayout
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Cells

variable {B d g : ℕ} {I R C K : Type}

namespace Layout

variable {J : Type}

@[expose] def repeatPerm (A : J → Layout B d g I K R) (l : Letters I d g) :
    Equiv.Perm (J × R) where
  toFun x := (x.1,(A x.1).perm l x.2)
  invFun x := (x.1,((A x.1).perm l).symm x.2)
  left_inv x := by simp
  right_inv x := by simp

@[expose] def repeatWire (A : J → Layout B d g I K R) (x y : J × R) :=
  if x.1 = y.1 then (A x.1).wire x.2 y.2 else Link.blank

@[expose] def repeatOn (A : J → Layout B d g I K R) : Layout B d g I K (J × R) where
  addr x := (A x.1).addr x.2
  endpoint := by rintro ⟨i,r⟩ j k h;exact (A i).endpoint h
  wire := repeatWire A
  diag := by intro x;simp [repeatWire,diag]
  symm := by
    rintro ⟨i,r⟩ ⟨j,s⟩
    by_cases h : i = j
    · subst j;simp [repeatWire];exact (A i).symm r s
    · simp [repeatWire,h,Ne.symm h];rfl
  perm := repeatPerm A
  coord := by
    rintro ⟨i,r⟩ ⟨j,s⟩
    by_cases h : i = j
    · subst j
      obtain ⟨q,hq⟩ := (A i).coord r s
      refine ⟨q,fun l => ?_⟩
      by_cases ht : (A i).perm l r = s <;> simp [repeatPerm,hq,delta,ht]
    · simp [repeatPerm,delta,h];exact named_zero
  modes := by
    rintro ⟨i,r⟩ ⟨j,s⟩ l t
    by_cases h : i = j
    · subst j;simp [repeatWire,repeatPerm];exact (A i).modes r s l t
    · simp [repeatWire,repeatPerm,h];rfl

variable (A : Layout B d g I K R) (D : Layout B d g I K C)

@[expose] def bothWire : R ⊕ C → R ⊕ C → Link B I d g
  | .inl r,.inl s => A.wire r s
  | .inr r,.inr s => D.wire r s
  | .inl _,.inr _ => .blank
  | .inr _,.inl _ => .blank

@[expose] def both : Layout B d g I K (R ⊕ C) where
  addr := Sum.elim A.addr D.addr
  endpoint := by
    rintro (r|c) j k h
    · exact A.endpoint h
    · exact D.endpoint h
  wire := A.bothWire D
  diag := by rintro (r|c) <;> simp [bothWire,diag]
  symm := by
    rintro (r|c) (s|t)
    · exact A.symm _ _
    · rfl
    · rfl
    · exact D.symm _ _
  perm l := Equiv.sumCongr (A.perm l) (D.perm l)
  coord := by
    rintro (r|c) (s|t)
    · obtain ⟨q,hq⟩ := A.coord r s
      refine ⟨q,fun l => ?_⟩
      by_cases h : A.perm l r = s <;> simp [delta,hq,h]
    · simp [delta];exact named_zero
    · simp [delta];exact named_zero
    · obtain ⟨q,hq⟩ := D.coord c t
      refine ⟨q,fun l => ?_⟩
      by_cases h : D.perm l c = t <;> simp [delta,hq,h]
  modes := by
    rintro (r|c) (s|t) l i
    · exact A.modes _ _ _ _
    · rfl
    · rfl
    · exact D.modes _ _ _ _

end Layout

end Cells
end ConnectedDS
