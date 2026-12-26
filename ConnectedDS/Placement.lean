module

public import ConnectedDS.ArmPins
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Reader

namespace Arms

set_option linter.unusedSectionVars false

open Border

variable {V W U K : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K]

variable {A B : Matrix V V ℤ} {Z Y : Matrix V K ℤ}

structure Placement (f : Branches A Z) (e : Wing W K ≃ V) : Prop where
  atD : ∀ i, e (pinD W i) = (f i).d
  atB : ∀ i, e (pinB W i) = (f i).b
  atA : ∀ i, e (pinA W i) = (f i).a
  atU : ∀ i, e (pinU W i) = (f i).u
  atR : ∀ i, e (pinR W i) = (f i).r

theorem place (f : Branches A Z) (h : Jets A Z)
    (hc : Fintype.card V = Fintype.card (Wing W K)) :
    ∃ e : Wing W K ≃ V, Placement f e := by
  obtain ⟨e,he⟩ := Input.extend_slot (I := W) f.tip (f.inj h) (hc.trans Fintype.card_sum)
  exact ⟨e,fun i => he (.inl (.inl (.inl i))),
    fun i => he (.inl (.inl (.inr i))),
    fun i => he (.inl (.inr i)),
    fun i => he (.inr (.inl i)),
    fun i => he (.inr (.inr i))⟩

namespace Placement
variable {f : Branches A Z} {e : Wing W K ≃ V} (q : Placement f e)
include q

theorem start_eq : Z.submatrix e id = start W K := by
  ext t i
  have he := congrFun (f i).start (e t)
  change Z (e t) i = _
  rw [start_col]
  simpa only [Matrix.col,transpose_apply,Pi.add_apply,← q.atA,← q.atU,point_pull] using he

theorem colB (M : Matrix W W ℤ) (Y : Matrix W K ℤ) (t : Wing W K) (i : K) :
    A (e t) (e (pinB W i)) = arm M Y t (pinB W i) := by
  rw [q.atB,← coord_point A,(f i).bb,Arms.colB]
  simp only [Pi.add_apply,← q.atA,← q.atD,point_pull]

theorem colA (M : Matrix W W ℤ) (Y : Matrix W K ℤ) (t : Wing W K) (i : K) :
    A (e t) (e (pinA W i)) = arm M Y t (pinA W i) := by
  rw [q.atA,← coord_point A,(f i).aa,Arms.colA]
  simp only [← q.atB,point_pull]

theorem colU (M : Matrix W W ℤ) (Y : Matrix W K ℤ) (t : Wing W K) (i : K) :
    A (e t) (e (pinU W i)) = arm M Y t (pinU W i) := by
  rw [q.atU,← coord_point A,(f i).uu,Arms.colU]
  simp only [← q.atR,point_pull]

theorem colR (M : Matrix W W ℤ) (Y : Matrix W K ℤ) (t : Wing W K) (i : K) :
    A (e t) (e (pinR W i)) = arm M Y t (pinR W i) := by
  rw [q.atR,← coord_point A,(f i).rr,Arms.colR]
  simp only [← q.atU,point_pull]

end Placement

@[expose] def outer (e : Wing W K ≃ V) (i : W) := e (.inl i)
@[expose] def entry (e : Wing W K ≃ V) (i : K) := e (pinD W i)

theorem Placement.restore {f : Branches A Z} {e : Wing W K ≃ V}
    (q : Placement f e) (ha : Adjacency A) (h : Jets A Z) :
    A.submatrix e e = arm (A.submatrix (outer e) (outer e)) (A.submatrix (outer e) (entry e)) := by
  let M := A.submatrix (outer e) (outer e)
  let Y := A.submatrix (outer e) (entry e)
  have hh : Adjacency (arm M Y) := arm_good M Y (ha.reindex _) (fun i j => ha.bits _ _)
  let ok (i j : Wing W K) := A (e i) (e j) = arm M Y i j
  have flip (i j : Wing W K) (ht : ok j i) : ok i j := by
    have hy : A (e i) (e j) = A (e j) (e i) := congrArg (fun N : Matrix V V ℤ => N (e j) (e i)) ha.symm
    have hx : arm M Y j i = arm M Y i j := congrArg (fun N : Matrix (Wing W K) (Wing W K) ℤ => N i j) hh.symm
    exact hy.trans (Eq.trans ht hx)
  have dd (i j : K) : ok (pinD W i) (pinD W j) := by
    change A (e (pinD W i)) (e (pinD W j)) = (0:ℤ)
    rw [q.atD,q.atD,f.end_zero h]
  have cc (i : W) (j : K) : ok (.inl i) (pinD W j) := rfl
  have hpart (i : W ⊕ K) (j : Wing W K) :
      ok j (Sum.elim Sum.inl (pinD W) i) := by
    rcases j with j|(((j|j)|j)|(j|j))
    · cases i <;> exact rfl
    · cases i with
      | inl i => exact flip _ _ (cc i j)
      | inr i => exact dd j i
    · exact flip _ _ (q.colB M Y _ _)
    · exact flip _ _ (q.colA M Y _ _)
    · exact flip _ _ (q.colU M Y _ _)
    · exact flip _ _ (q.colR M Y _ _)
  ext i j
  change ok i j
  rcases j with j|(((j|j)|j)|(j|j))
  · exact hpart (.inl j) i
  · exact hpart (.inr j) i
  · exact q.colB M Y _ _
  · exact q.colA M Y _ _
  · exact q.colU M Y _ _
  · exact q.colR M Y _ _

end Arms

end Reader
end ConnectedDS
