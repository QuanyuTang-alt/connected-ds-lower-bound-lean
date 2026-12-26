module

public import ConnectedDS.Frames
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
variable {P : Marked (X ⊕ I) (K ⊕ J)} {Q : Marked W (Key K J)} {e : Space X I ≃ W}
  [Fintype X] [Fintype I] [Fintype W]

variable {A : Marked (X ⊕ I) (K ⊕ J)} {Y : Marked W' (Key K J)} {g : Space X I ≃ W'}

omit [Fintype X] [Fintype W] [Fintype I] in
theorem Frame.lift (h : Frame P Q e) (hy : Frame A Y g) (f : P.graph ≃g A.graph)
    (hf : ∀ k v, v ∈ P.sets k ↔ f v ∈ A.sets k)
    (p : Equiv.Perm I) (hp : ∀ i, f (.inr i) = .inr (p i)) : Q.Same Y := by
  let k : Equiv.Perm (Space X I) := Equiv.sumCongr f.toEquiv (Equiv.sumCongr p p)
  have km (i : I) : k (mid i) = mid (p i) := rfl
  have kt (i : I) : k (tip i) = tip (p i) := rfl
  have kr (i : I) : k (root i) = root (p i) := congrArg Sum.inl (hp i)
  have hm (i : I) (v : Space X I) :
      Y.graph.Adj (g (k (mid i))) (g (k v)) ↔ Q.graph.Adj (e (mid i)) (e v) := by
    rw [km,hy.midEdge,h.midEdge,← kt,← kr,k.injective.eq_iff,k.injective.eq_iff]
  have ht (i : I) (v : Space X I) :
      Y.graph.Adj (g (k (tip i))) (g (k v)) ↔ Q.graph.Adj (e (tip i)) (e v) := by
    rw [kt,hy.tipEdge,h.tipEdge,← km,k.injective.eq_iff]

  have he (u v : Space X I) :
      Y.graph.Adj (g (k u)) (g (k v)) ↔ Q.graph.Adj (e u) (e v) := by
    rcases u with u|(i|i)
    · rcases v with v|(i|i)
      · change Y.graph.Adj (g (.inl (f u))) (g (.inl (f v))) ↔ _
        rw [hy.base,h.base,f.map_rel_iff]
      · rw [Y.graph.adj_comm,Q.graph.adj_comm]
        exact hm i _
      · rw [Y.graph.adj_comm,Q.graph.adj_comm]
        exact ht i _
    · exact hm i _
    · exact ht i _
  let b := e.symm.trans (k.trans g)
  have hb (u : Space X I) : b (e u) = g (k u) := by simp [b]
  have iso : ∀ u v, Y.graph.Adj (b u) (b v) ↔ Q.graph.Adj u v := by
    intro u v;obtain ⟨u,rfl⟩ := e.surjective u;obtain ⟨v,rfl⟩ := e.surjective v
    rw [hb,hb,he]
  refine ⟨{ toEquiv := b, map_rel_iff' := iso _ _ },?_⟩
  intro j w
  change w ∈ Q.sets j ↔ b w ∈ Y.sets j
  obtain ⟨u,rfl⟩ := e.surjective w
  rw [hb]
  have ho (t : K ⊕ J) : e u ∈ Q.sets (old t) ↔ g (k u) ∈ Y.sets (old t) := by
    rw [h.columns,hy.columns]
    constructor
    · rintro ⟨v,hv,rfl⟩; exact ⟨f v,(hf _ _).mp hv,rfl⟩
    · rintro ⟨v,hv,hk⟩;obtain ⟨z,rfl⟩ := f.toEquiv.surjective v
      exact ⟨z,(hf _ _).mpr hv,k.injective hk⟩
  rcases j with t|t|i
  · exact ho (.inl t)
  · exact ho (.inr t)
  · rw [show (Sum.inr (Sum.inr i) : Key K J) = pin i from rfl,h.layers,hy.layers]
    have hl (r : I) : k (level i r) = level i (p r) := by
      fin_cases i
      · exact kt r
      · exact km r
      · exact kr r
    constructor
    · rintro ⟨v,rfl⟩;exact ⟨_,(hl _).symm⟩
    · rintro ⟨v,hv⟩
      obtain ⟨r,rfl⟩ := p.surjective v
      exact ⟨_,k.injective ((hl r).trans hv)⟩

end Pads

end Cells
end ConnectedDS
