module

public import ConnectedDS.GadgetLaws
public import ConnectedDS.Reassemble
public import ConnectedDS.ReadLists
public import ConnectedDS.Substitution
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

abbrev Letter (S : Scheme) (K : Type) := K × Bool → Fin S.d → Equiv.Perm (Fin S.g)
abbrev Tape (S : Scheme) (K : Type) := Fin S.B → S.Letter K
abbrev Machine (S : Scheme) (K R D : Type) := Board S.B R K (S.Letter K) D
abbrev Outcome (S : Scheme) (U : S.Values) := S.Lists × ↥U.values

@[expose] def read (S : Scheme) (a : S.Tape K) : S.Catalog (K × Bool) :=
  fun i j => a j i

theorem read_inj : Function.Injective (S.read (K := K)) :=
  fun _ _ h => funext fun j => funext fun i => congrFun (congrFun h i) j

@[expose] def write (S : Scheme) (U : S.Values) (v : K → S.Outcome U) : S.Tape K :=
  fun j i => if i.2 then U.word (v i.1).2 j else (v i.1).1 j

@[expose] def law (S : Scheme) (U : S.Values) : Sample (S.Outcome U) :=
  poleSample S.pole (fun z : ↥U.values => z.val)

theorem outcome_nonempty (U : S.Values) : Nonempty (S.Outcome U) := by
  have h := U.many
  have hh : 0 < Fintype.card S.Lists := Fintype.card_pos
  have ha : U.values.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn,card_empty,zero_pow (by decide : 4 ≠ 0)] at h
    exact (not_lt_of_ge h) hh
  obtain ⟨z,hz⟩ := ha
  exact ⟨fun _ _ => Equiv.refl _,⟨z,hz⟩⟩

variable [Fintype R] [Fintype K] [Fintype D] [DecidableEq K]
  [Fintype W] {T : S.Machine K R D}
  {H : Reader W K R D d} {U : S.Values}

structure Encodes (T : S.Machine K R D) (U : S.Values) : Prop where
  large : 1024 ≤ S.g
  size : 2 ≤ S.n
  ratio : ∀ a b : S.Tape K, ∀ᶠ t in atTop,
    (shift (T.component a) t).det * (S.signature (Fintype.card K) (S.read b)).eval t =
    (shift (T.component b) t).det * (S.signature (Fintype.card K) (S.read a)).eval t
  gain : ∀ v : K → S.Outcome U, Emits T (S.write U v) ((S.law U).subst v)

set_option maxHeartbeats 600000 in
theorem Encodes.decode (h : Encodes T U) (hh : H.DisjointMarks)
    {X : Type} [Fintype X] [DecidableEq X] {P Q : Marked X K}
    {a b : S.Tape K} (hp : P.Generating) (hs : Stats T d a b)
    (he : spectrum (P.attach (T.gadget a H)) = spectrum (Q.attach (T.gadget b H))) :
    a = b := by
  have hb := Cells.Stats.det (p := S.signature (Fintype.card K) (S.read a))
    (q := S.signature (Fintype.card K) (S.read b)) hs hh (h.ratio a b)
  exact read_inj (read_lists (u := S.read a) (v := S.read b) h.large h.size hp (T.gadget_disjoint a H hh)
    (T.gadget_disjoint b H hh) he hb)

end Scheme
end ConnectedDS
