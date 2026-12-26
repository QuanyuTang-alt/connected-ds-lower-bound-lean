module

public import ConnectedDS.TrialCount
public import ConnectedDS.Apparatus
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

open Sizing Input Real
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

variable {N n y k l v : ℕ} [Fintype R] [Fintype D] [Fintype W] {U : S.Values}

@[expose] def coefficient (K : Type) [Fintype K] := 11+16*volume K

/-- The sizes of all the finite types entering the assembly, prior to the
choice of the reader cliques. -/
structure Equipped (T : S.Machine K R D) (U : S.Values) (y : ℕ) [Fintype K] [DecidableEq K] : Prop where
  encode : Encodes T U
  roles : Fintype.card R ≤ y
  ports : Fintype.card (K ⊕ Cells.Extra R D S.q) ≤ y
  sites : Fintype.card (Cells.Site S.B R) ≤ coefficient K*S.r
  bits : Fintype.card (Code R D S.q) ≤ S.q^7

theorem equipped (K : Type) [Fintype K] [DecidableEq K]
    (h : S.Rounded N) (g : Gauge N y k) (hw : 11000000 ≤ log N)
    (hv : volume K ≤ S.q) (hq : 2000 ≤ S.q) (U : S.Values) :
    ∃ (R D : Type) (_fr : Fintype R) (_fd : Fintype D) (T : S.Machine K R D), Equipped T U y := by
  have hr : Fintype.card (S.Roles K) ≤ S.q^2 :=
    (roles_le S).trans ((Nat.mul_le_mul_right _ hv).trans_eq (sq _).symm)
  have hu := g.q_le h
  exact ⟨S.Roles K,S.Keys K,inferInstance,inferInstance,S.engine K (h.alphabet hw) (h.blocks g.pos) U,
    engine_encodes K (h.alphabet hw) (h.blocks g.pos) U,
    hr.trans ((Nat.pow_le_pow_right S.q_pos (by decide : 2 ≤ 8)).trans hu),
    (S.marks_le hv hq).trans hu,S.site_le,S.code_le hv hq⟩

end Scheme
end ConnectedDS
