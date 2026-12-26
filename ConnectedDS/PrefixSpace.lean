module

public import ConnectedDS.InputGraph
public import ConnectedDS.ActiveAtom
public import ConnectedDS.Wide
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Module
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Input
open Chance Walks Krylov
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] {r l : ℕ}
  {G : SimpleGraph I} {σ : Toss I r} {t : F} {x : Vertex I r → F}

@[expose] def live (I : Type) (r l : ℕ) : Set (Vertex I r) :=
  {x | match x with
    | .inl (.inl _) => True
    | .inl (.inr j) => j.val < l
    | .inr (.inl j) => j.val < l
    | .inr (.inr j) => j.val < l}

@[expose] def space (G : SimpleGraph I) (σ : Toss I r) (t : F) (l : ℕ) :=
  kernel (Walks.pencil (X G σ) t) (live I r l)

@[expose] def level (G : SimpleGraph I) (σ : Toss I r) (t : F) (l : ℕ) :=
  finrank F (space G σ t l)

structure Equations (G : SimpleGraph I) (σ : Toss I r) (t : F) (l : ℕ)
    (x : Vertex I r → F) : Prop where
  off : ∀ j : Fin r, l ≤ j.val → x (ctr j) = 0 ∧ x (mid j) = 0 ∧ x (endpt j) = 0
  base : t • (x ∘ core) = Walks.liftM F (G.adjMatrix ℤ) *ᵥ (x ∘ core) +
    ∑ j, x (ctr j) • liftV F (cols ℤ (cables σ) j)
  center : ∀ j : Fin r, j.val < l →
    t*x (ctr j) = bits F (edge σ j) ⬝ᵥ (x ∘ Sum.inl) + x (mid j)
  middle : ∀ j : Fin r, t*x (mid j) = x (ctr j) + x (endpt j)
  tip : ∀ j : Fin r, t*x (endpt j) = x (mid j)

theorem equations : x ∈ space G σ t l ↔ Equations G σ t l x := by
  rw [space,kernel_mem]
  constructor
  · rintro ⟨h,h'⟩
    have hh (j : Fin r) (hj : l ≤ j.val) : x (ctr j) = 0 ∧ x (mid j) = 0 ∧ x (endpt j) = 0 :=
      ⟨h _ (not_lt.mpr hj),h _ (not_lt.mpr hj),h _ (not_lt.mpr hj)⟩
    refine ⟨hh,?_,fun j hj => (h' (ctr j) hj).trans (ctr_mul G σ x j),?_,?_⟩
    · funext i
      exact (h' (core i) trivial).trans (core_mul G σ x i)
    · intro j
      by_cases hj : j.val < l
      · exact (h' (mid j) hj).trans (mid_mul G σ x j)
      · obtain ⟨ha,hb,hc⟩ := hh j (not_lt.mp hj)
        rw [ha,hb,hc,mul_zero,add_zero]
    · intro j
      by_cases hj : j.val < l
      · exact (h' (endpt j) hj).trans (endpt_mul G σ x j)
      · obtain ⟨_,hb,hc⟩ := hh j (not_lt.mp hj)
        rw [hb,hc,mul_zero]
  · intro h
    constructor
    · rintro ((i|j)|(j|j)) hi
      · exact (hi trivial).elim
      · exact (h.off j (not_lt.mp hi)).1
      · exact (h.off j (not_lt.mp hi)).2.1
      · exact (h.off j (not_lt.mp hi)).2.2
    · rintro ((i|j)|(j|j)) hi
      · exact (congrFun h.base i).trans (core_mul G σ x i).symm
      · exact (h.center j hi).trans (ctr_mul G σ x j).symm
      · exact (h.middle j).trans (mid_mul G σ x j).symm
      · exact (h.tip j).trans (endpt_mul G σ x j).symm

omit [DecidableEq I] in
theorem Equations.no_centres (h : Equations G σ t l x) (hz : ∀ j, x (ctr j) = 0) :
    Walks.liftM F (G.adjMatrix ℤ) *ᵥ (x ∘ core) = t • (x ∘ core) := by
  simpa only [hz,zero_smul,sum_const_zero,add_zero] using h.base.symm

omit [DecidableEq I] in
theorem Equations.pair (h : Equations G σ t l x) (j : Fin r) :
    (t*t-1)*x (endpt j) = x (ctr j) := by
  rw [sub_mul,one_mul,mul_assoc,h.tip,h.middle,add_sub_cancel_right]

end Input
end ConnectedDS
