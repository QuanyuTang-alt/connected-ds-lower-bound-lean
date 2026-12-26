module

public import ConnectedDS.Machine
public import ConnectedDS.InkNumber
public import ConnectedDS.Assemble
public import ConnectedDS.InputTheorem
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

open Input Real
variable {N n r l : ℕ} {z : ℝ} {A C : Finset (Exterior n r l)}
  [Fintype R] [Fintype D] [Fintype W] {T : S.Machine (Tags l) R D}
  {H : Reader W (Tags l) R D d} {U : S.Values}

abbrev TrialSpace (n r : ℕ) := Vertex (Fin n) r

structure Prepared (T : S.Machine (Tags l) R D) (H : Reader W (Tags l) R D d)
    (C : Finset (Exterior n r l)) : Prop where
  digits : S.B < 2^d
  disjoint : H.DisjointMarks
  connected : H.graph.Connected
  occupied : ∀ j, (H.sets j).Nonempty
  unpacks : ∀ a, ∀ P ∈ C, Unpacks (T.full a P d) H

theorem Prepared.recover (h : Prepared T H C) (he : Encodes T U)
    (hf : Families n r l z A C) (a : S.Tape (Tags l))
    (P : Exterior n r l) (hp : P ∈ C) (G : SimpleGraph (TrialSpace n r ⊕ Mount S.B R W))
    (hg : spectrum G = spectrum (P.attach (T.gadget a H))) :
    ∃ Q ∈ A, Nonempty (Q.attach (T.gadget a H) ≃g G) := by
  obtain ⟨b,Q,hq,hs,⟨e⟩⟩ := Cells.comparison hf hp h.digits (h.unpacks a P hp) hg
  have hb := he.decode h.disjoint (hf.valid P hp).1 hs (hg.symm.trans (spectrum_iso e).symm)
  subst b
  exact ⟨Q,hq,⟨e⟩⟩

@[expose] def trial (U : S.Values) (T : S.Machine (Tags l) R D)
    (H : Reader W (Tags l) R D d) (A C : Finset (Exterior n r l))
    (hn : Fintype.card (TrialSpace n r) + Fintype.card (Mount S.B R W) = N) : Experiment N :=
  letI := outcome_nonempty U
  bundleTrial (n-r) A C (S.law U) (fun v => T.number (S.write U v) d)
    (fun v => T.gadget (S.write U v) H) hn

theorem Prepared.recognize (h : Prepared T H C) (he : Encodes T U)
    (hf : Families n r l z A C)
    (hn : Fintype.card (TrialSpace n r) + Fintype.card (Mount S.B R W) = N) :
    (trial U T H A C hn).Recognition := by
  let _ : Nonempty (S.Outcome U) := outcome_nonempty U
  unfold trial
  refine bundleTriald hn hf.sub hf.reps (fun P hp => (hf.valid P hp).1)
    (fun v => T.gadget_disjoint _ H h.disjoint)
    (fun v => T.gadget_connected _ H h.connected h.occupied)
    (fun v => T.gadget_occupied _ H h.occupied)
    (fun v => (he.gain v).projects h.disjoint) ?_
    (fun v => h.recover he hf (S.write U v))
  intro v w hv
  exact (T.stats hv).invariant h.disjoint (he.gain v) (he.gain w)

end Scheme
end ConnectedDS
