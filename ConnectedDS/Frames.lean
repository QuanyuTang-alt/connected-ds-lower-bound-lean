module

public import ConnectedDS.BaseRecognition
public import ConnectedDS.PendElim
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

namespace Pads
variable {X I K J W W' : Type}

abbrev Space (X I : Type) := (X ⊕ I) ⊕ I ⊕ I
abbrev Key (K J : Type) := K ⊕ (J ⊕ Fin 3)
abbrev root (i : I) : Space X I := .inl (.inr i)
abbrev mid (i : I) : Space X I := .inr (.inl i)
abbrev tip (i : I) : Space X I := .inr (.inr i)
abbrev pin (i : Fin 3) : Key K J := .inr (.inr i)
@[expose] def old : K ⊕ J → Key K J
  | .inl k => .inl k
  | .inr j => .inr (.inl j)

@[expose] def level (i : Fin 3) : I → Space X I :=
  if i = 0 then tip else if i = 1 then mid else root

theorem level_inj (i : Fin 3) : Function.Injective (level (X := X) (I := I) i) := by
  intro k j h
  fin_cases i <;> simp [level,tip,mid,root] at h <;> exact h

structure Frame (P : Marked (X ⊕ I) (K ⊕ J)) (Q : Marked W (Key K J))
    (e : Space X I ≃ W) : Prop where
  base : ∀ v w, Q.graph.Adj (e (.inl v)) (e (.inl w)) ↔ P.graph.Adj v w
  tipEdge : ∀ i v, Q.graph.Adj (e (tip i)) (e v) ↔ v = mid i
  midEdge : ∀ i v, Q.graph.Adj (e (mid i)) (e v) ↔ v = tip i ∨ v = root i
  layers : ∀ i v, e v ∈ Q.sets (pin i) ↔ v ∈ Set.range (level i)
  columns : ∀ k v, e v ∈ Q.sets (old k) ↔ ∃ u ∈ P.sets k, v = Sum.inl u

variable {P : Marked (X ⊕ I) (K ⊕ J)} {Q : Marked W (Key K J)} {e : Space X I ≃ W}

theorem Frame.level_mem (h : Frame P Q e) (i : Fin 3) (v : W) :
    v ∈ Q.sets (pin i) ↔ v ∈ Set.range (e ∘ level i) := by
  obtain ⟨v,rfl⟩ := e.surjective v
  rw [h.layers];simp [Set.mem_range]

theorem Frame.disjoint (h : Frame P Q e) (i : K ⊕ J) (j : Fin 3) (hj : j ≠ 2) :
    Disjoint (Q.sets (old i)) (Q.sets (pin j)) := by
  apply Set.disjoint_left.mpr
  intro w hu hv
  obtain ⟨v,rfl⟩ := e.surjective w
  obtain ⟨v,_,rfl⟩ := (h.columns _ _).mp hu
  obtain ⟨k,hk⟩ := (h.layers _ _).mp hv
  fin_cases j <;> simp [level,mid,tip] at hk hj

end Pads

end Cells
end ConnectedDS
