module

public import ConnectedDS.RareFree
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Input
open Chance Krylov
variable {I : Type} {r : ℕ}

abbrev Site (I : Type) (r : ℕ) := I ⊕ Fin r
abbrev Toss (I : Type) (r : ℕ) := Fin r → Site I r → Bool

@[expose] def addr (j : Fin r) : Site I r → Fin r × Site I r
  | .inl i => (j,.inl i)
  | .inr k => if j < k then (k,.inr j) else (j,.inr k)

@[expose] def edge (σ : Toss I r) (j : Fin r) (x : Site I r) :=
  if x = .inr j then false else σ (addr j x).1 (addr j x).2

theorem edge_symm (σ : Toss I r) (i j : Fin r) :
    edge σ i (.inr j) = edge σ j (.inr i) := by
  rcases lt_trichotomy i j with h|rfl|h
  · simp [edge,addr,h,h.ne,h.ne',h.not_gt]
  · rfl
  · simp [edge,addr,h,h.ne,h.ne',h.not_gt]

theorem addr_cases (j : Fin r) (x : Site I r) :
    addr j x = (j,x) ∨ ∃ k, x = .inr k ∧ addr j x = (k,.inr j) := by
  cases x with
  | inl i => exact .inl rfl
  | inr k =>
    by_cases h : j < k
    · exact .inr ⟨k,rfl,by simp [addr,h]⟩
    · exact .inl (by simp [addr,h])

theorem addr_eq {j k : Fin r} {x y : Site I r} (h : addr j x = addr k y) :
    (j = k ∧ x = y) ∨ (x = .inr k ∧ y = .inr j) := by
  rcases addr_cases j x with h1|⟨a,rfl,h1⟩ <;>
    rcases addr_cases k y with h2|⟨b,rfl,h2⟩ <;>
    rw [h1,h2] at h <;> simp only [Prod.mk.injEq,Sum.inr.injEq] at * <;> grind

@[expose] def active (G : SimpleGraph I) (σ : Toss I r) : SimpleGraph (Site I r) where
  Adj x y := match x,y with
    | .inl i,.inl j => G.Adj i j
    | .inl i,.inr j => edge σ j (.inl i) = true
    | .inr j,y => edge σ j y = true
  symm := by
    constructor
    rintro (i|i) (j|j)
    · exact fun h => (G.adj_comm i j).mp h
    · exact id
    · exact id
    · exact fun h => (edge_symm σ i j).symm.trans h
  loopless := by
    constructor
    rintro (i|i)
    · exact G.loopless.irrefl i
    · change edge σ i (.inr i) ≠ true
      simp [edge]

@[expose] def cables (σ : Toss I r) (j : Fin r) (i : I) := σ j (.inl i)

theorem left_entry (G : SimpleGraph I) (σ : Toss I r) (i k : I) :
    (active G σ).adjMatrix ℤ (.inl i) (.inl k) = G.adjMatrix ℤ i k := by
  rw [SimpleGraph.adjMatrix_apply,SimpleGraph.adjMatrix_apply]
  exact if_congr Iff.rfl rfl rfl

theorem row_entry (G : SimpleGraph I) (σ : Toss I r) (j : Fin r) (x : Site I r) :
    (active G σ).adjMatrix ℤ (.inr j) x = digit ℤ (edge σ j x) := by
  rw [SimpleGraph.adjMatrix_apply,digit]
  exact if_congr Iff.rfl rfl rfl

theorem top_entry (G : SimpleGraph I) (σ : Toss I r) (i : I) (j : Fin r) :
    (active G σ).adjMatrix ℤ (.inl i) (.inr j) = cols ℤ (cables σ) j i := by
  rw [SimpleGraph.adjMatrix_apply]
  by_cases h : σ j (.inl i) = true <;> simp [active,edge,addr,cables,cols,bits,digit,h]

end Input
end ConnectedDS
