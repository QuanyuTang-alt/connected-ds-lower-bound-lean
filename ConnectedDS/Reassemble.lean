module

public import ConnectedDS.GadgetSector
public import ConnectedDS.SameMoments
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

variable {V W K X : Type}

/-- The output of the clique reader, stated on an arbitrary competing graph. -/
@[expose] def Unpacks [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (C : Marked V K) (H : Marked W K) :=
  ∀ {X : Type} [Fintype X] [DecidableEq X], ∀ G : SimpleGraph X,
    spectrum G = spectrum (C.attach H) →
    ∃ Q : Marked V K, Input.EqualMoments C Q 2 ∧ Border.Units (Q.graph.adjMatrix ℤ) ∧
      Nonempty (Q.attach H ≃g G)

variable {B d : ℕ} {R L D : Type} {T : Board B R K L D} {a : Fin B → L}
  [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]
  [Fintype R] [Fintype K] [Fintype D] {H : Reader W K R D d}

theorem reassemble {P : Marked X K} (hb : B < 2^d)
    (hr : Unpacks (T.full a P d) H)
    {G : SimpleGraph (X ⊕ Mount B R W)}
    (hg : spectrum G = spectrum (P.attach (T.gadget a H))) :
    ∃ b : Fin B → L, ∃ P' : Marked X K,
      Stats T d a b ∧ Input.EqualMoments P P' 2 ∧ Border.Units (P'.graph.adjMatrix ℤ) ∧
      Nonempty (P'.attach (T.gadget b H) ≃g G) := by
  obtain ⟨Q,hm,hu,⟨e⟩⟩ := hr G (hg.trans (spectrum_iso (T.gadget_iso a H P)))
  obtain ⟨b,P',he⟩ := recognition hb rfl hm hu
  have hh : Input.EqualMoments (T.full a P d) (T.full b P' d) 2 :=
    fun t ht i j => (hm t ht i j).trans ((he.moments 2) t ht i j).symm
  obtain ⟨f⟩ := he.attach_iso (.refl H)
  exact ⟨b,P',full_gram hh,T.full_external a b hh,(T.full_units b P' d).mp (he.units hu),
    ⟨(T.gadget_iso b H P').trans (f.trans e)⟩⟩

open Input
variable {n r l : ℕ} {z : ℝ} {A C : Finset (Exterior n r l)}
  {T : Board B R (Tags l) L D} {H : Reader W (Tags l) R D d}

theorem comparison {P : Exterior n r l} (hf : Families n r l z A C) (hp : P ∈ C)
    (hb : B < 2^d) (hr : Unpacks (T.full a P d) H)
    {G : SimpleGraph (Vertex (Fin n) r ⊕ Mount B R W)}
    (hg : spectrum G = spectrum (P.attach (T.gadget a H))) :
    ∃ b : Fin B → L, ∃ Q ∈ A, Stats T d a b ∧ Nonempty (Q.attach (T.gadget b H) ≃g G) := by
  obtain ⟨b,P',hs,hm,hu,⟨e⟩⟩ := reassemble hb hr hg
  obtain ⟨Q,hq,he⟩ := hf.recover hp hm hu (by rw [Input.card_vertex,Fintype.card_fin])
  obtain ⟨f⟩ := he.attach_iso (.refl (T.gadget b H))
  exact ⟨b,Q,hq,hs,⟨f.trans e⟩⟩

end Cells
end ConnectedDS
