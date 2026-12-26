module

public import ConnectedDS.PadStandard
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

open Input
variable [DecidableEq W] [DecidableEq X]

omit [Fintype X] [Fintype W] [DecidableEq X] [DecidableEq W] [Fintype I] in
theorem Frame.model_iso (h : Frame P Q e) (i : Fin r ≃ I)
    (G : SimpleGraph (Input.Site X r))
    (hg : ∀ u v, G.Adj u v ↔ P.graph.Adj (Sum.map id i u) (Sum.map id i v)) :
    Nonempty ((model (b := 0) G (fun _ => ∅)).graph ≃g Q.graph) := by
  let f : Vertex X r ≃ Space X I :=
    Equiv.sumCongr (Equiv.sumCongr (Equiv.refl _) i) (Equiv.sumCongr i i)
  let H := model (b := 0) G (fun _ => ∅)
  have hm (j : Fin r) (v : Vertex X r) :
      Q.graph.Adj (e (f (Input.mid j))) (e (f v)) ↔ H.graph.Adj (Input.mid j) v := by
    rw [show f (Input.mid j) = mid (i j) from rfl,h.midEdge,model_mid,
      ← show f (endpt j) = tip (i j) from rfl,← show f (ctr j) = root (i j) from rfl,
      f.injective.eq_iff,f.injective.eq_iff]
  have ht (j : Fin r) (v : Vertex X r) :
      Q.graph.Adj (e (f (endpt j))) (e (f v)) ↔ H.graph.Adj (endpt j) v := by
    rw [show f (endpt j) = tip (i j) from rfl,h.tipEdge,model_tip,
      ← show f (Input.mid j) = mid (i j) from rfl,f.injective.eq_iff]
  have he (u v : Vertex X r) : Q.graph.Adj (e (f u)) (e (f v)) ↔ H.graph.Adj u v := by
    rcases u with u|(j|j)
    · rcases v with v|(j|j)
      · rw [show f (.inl u) = .inl (Sum.map id i u) from rfl,
          show f (.inl v) = .inl (Sum.map id i v) from rfl,h.base,model_active,hg]
      · rw [Q.graph.adj_comm,H.graph.adj_comm];exact hm _ _
      · rw [Q.graph.adj_comm,H.graph.adj_comm];exact ht _ _
    · exact hm _ _
    · exact ht _ _
  exact ⟨{ toEquiv := f.trans e, map_rel_iff' := he _ _ }⟩

theorem Frame.units (h : Frame P Q e) :
    Border.Units (Q.graph.adjMatrix ℤ) ↔ Border.Units ((P.graph.comap Sum.inl).adjMatrix ℤ) := by
  let i := (Fintype.equivFin I).symm
  let G := P.graph.comap (Sum.map id i)
  obtain ⟨f⟩ := h.model_iso i G (by intros;rfl)
  have hh : Border.Units (Q.graph.adjMatrix ℤ) ↔
      Border.Units ((model (b := 0) G (fun _ => ∅)).graph.adjMatrix ℤ) :=
    ⟨Border.Units.map f.symm,Border.Units.map f⟩
  rw [hh,model_matrix,body_units]
  rfl

theorem dress_units [DecidableEq I] (P : Marked X K) (T : Marked I K) (Z : J → Set I) :
    Border.Units ((dress P T Z).graph.adjMatrix ℤ) ↔ Border.Units (P.graph.adjMatrix ℤ) := by
  rw [(standard P T Z).units]
  rfl

end Pads

end Cells
end ConnectedDS
