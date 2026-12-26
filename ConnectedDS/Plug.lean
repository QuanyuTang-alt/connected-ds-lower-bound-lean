module

public import ConnectedDS.FullMoments
public import ConnectedDS.MarkShift
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Filter
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Cells

variable {V K J W X I : Type}

abbrev refocus (T : Marked V K) (Z : J → Set V) : Marked V J := ⟨T.graph,Z⟩
abbrev back (H : Marked W (K ⊕ J)) := refocus H (H.sets ∘ Sum.inr)
abbrev front (H : Marked W (K ⊕ J)) := refocus H (H.sets ∘ Sum.inl)

@[expose] def plug (T : Marked V K) (Z : J → Set V) (H : Marked W (K ⊕ J)) :
    Marked (V ⊕ W) K where
  graph := (refocus T Z).attach (back H)
  sets k := {x | Sum.elim (· ∈ T.sets k) (· ∈ H.sets (.inl k)) x}

variable (P : Marked X K) (T : Marked V K) (Z : J → Set V) (H : Marked W (K ⊕ J))

theorem plug_cols :
    (plug T Z H).cols = fromRows T.cols (front H).cols := by
  ext (i|w) k <;> simp [Marked.cols,incidence,marks,plug,refocus] <;> split <;> simp_all

theorem plug_disjoint (ht : T.DisjointMarks) (hh : H.DisjointMarks) :
    (plug T Z H).DisjointMarks := by
  rintro k l (i|w) hk hl
  · exact ht k l i hk hl
  · exact Sum.inl.inj (hh _ _ w hk hl)

theorem plug_nonempty (hh : ∀ k, (H.sets k).Nonempty) :
    ∀ k, ((plug T Z H).sets k).Nonempty := by
  intro k
  obtain ⟨w,hw⟩ := hh (.inl k)
  exact ⟨Sum.inr w,hw⟩

theorem plug_connected (hc : H.graph.Connected) (hh : ∀ k, (H.sets k).Nonempty)
    (hz : ∀ v, ∃ j, v ∈ Z j) : (plug T Z H).graph.Connected := by
  let f : H.graph →g (plug T Z H).graph := { toFun := Sum.inr, map_rel' := fun h => h }
  obtain ⟨w,hw⟩ := H.graph.connected_iff_exists_forall_reachable.mp hc
  apply (plug T Z H).graph.connected_iff_exists_forall_reachable.mpr
  refine ⟨Sum.inr w,?_⟩
  rintro (v|y)
  · obtain ⟨j,hj⟩ := hz v
    obtain ⟨y,hy⟩ := hh (.inr j)
    have he : (plug T Z H).graph.Adj (.inr y) (.inl v) := ⟨j,hj,hy⟩
    exact ((hw y).map f).trans he.reachable
  · exact (hw y).map f

@[expose] def plug_iso : P.attach (plug T Z H) ≃g (glue P T Z).attach H where
  toEquiv := (Equiv.sumAssoc _ _ _).symm
  map_rel_iff' := by
    rintro (x|v|w) (y|z|h) <;>
      simp [Marked.attach,join,plug,glue,Sum.exists]

theorem back_disjoint (hh : H.DisjointMarks) : (back H).DisjointMarks :=
  fun _ _ w hi hj => Sum.inr.inj (hh _ _ w hi hj)

theorem plug_adj [Fintype J] (hh : H.DisjointMarks) :
    (plug T Z H).adj = fromBlocks T.adj ((refocus T Z).cols * (back H).colsᵀ)
      ((back H).cols * (refocus T Z).colsᵀ) H.adj :=
  Marked.real_attach (refocus T Z) (back_disjoint H hh)

end Cells
end ConnectedDS
