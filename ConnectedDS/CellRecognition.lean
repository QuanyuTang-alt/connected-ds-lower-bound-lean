module

public import ConnectedDS.PadStandard
public import ConnectedDS.FrameArrange
public import ConnectedDS.LiftFrame
public import ConnectedDS.PeelMarks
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
  [Fintype I] [Fintype W] [Fintype X]

omit [Fintype X] [Fintype W] in
theorem lift_same {A : Marked (X ⊕ I) (K ⊕ J)} {Y : Marked W' (Key K J)}
    {g : Space X I ≃ W'} (h : Frame P Q e) (hy : Frame A Y g)
    (ha : P.Same A) (hs : Split A) (hp : ∀ i, ∃ j, Sum.inr i ∈ P.sets (.inr j)) :
    Q.Same Y := by
  obtain ⟨f,hf⟩ := ha
  have hh (i : I) : ∃ t, f (.inr i) = Sum.inr t := by
    obtain ⟨j,hj⟩ := hp i
    have hv := (hf _ _).mp hj
    cases ht : f (.inr i) with
    | inr t => exact ⟨_,rfl⟩
    | inl x =>
      rw [ht] at hv
      have he := hs.2 j x
      simp [Input.col,Input.vec,hv] at he
  choose p hq using hh
  have hi : Function.Injective p := by
    intro i j he
    exact Sum.inr.inj (f.injective ((hq i).trans (by rw [he,hq j])))
  exact h.lift hy f hf (Equiv.ofBijective p (Finite.injective_iff_bijective.mp hi)) hq

end Pads

open Pads

variable {B d : ℕ} {R K L D X W : Type}
  {T : Board B R K L D} {a : Fin B → L} {P : Marked X K}
  [Fintype X] [Fintype W] [Fintype R] [Fintype K] [Fintype D]

@[expose] def Board.full (T : Board B R K L D) (a : Fin B → L) (P : Marked X K) (d : ℕ) :=
  dress P (T.core a) (T.aux a d)

omit [Fintype X] [Fintype K] [Fintype D] [Fintype R] in
theorem Board.cover (T : Board B R K L D) (a : Fin B → L) (P : Marked X K) (d : ℕ)
    (x : Site B R) : ∃ j, Sum.inr x ∈ (T.model a P d).sets (.inr j) := by
  refine ⟨.inl (kind x.2),x,?_,rfl⟩
  change role (kind x.2) x = 1
  simp [role,delta]

theorem recognition [DecidableEq W] {Q : Marked W (Key K (Code R D d))}
    (hb : B < 2 ^ d) (hc : Fintype.card (X ⊕ WithPaths (Site B R)) = Fintype.card W)
    (hm : Input.EqualMoments (T.full a P d) Q 2) (hu : Border.Units (Q.graph.adjMatrix ℤ)) :
    ∃ b : Fin B → L, ∃ P' : Marked X K, (T.full b P' d).Same Q := by
  have h := standard P (T.core a) (T.aux a d)
  obtain ⟨A,e,he⟩ := arrange h hc.symm hm hu
  have hs := split_glue P (T.core a) (T.aux a d)
  have hh := peel hs h he hm
  obtain ⟨b,P',ha⟩ := base_recognition (T := T) (a := a) (P := P) hb rfl hh
  exact ⟨b,P',lift_same (standard P' (T.core b) (T.aux b d)) he ha (hs.transfer h he hm)
    (T.cover b P' d)⟩

end Cells
end ConnectedDS
