module

public import ConnectedDS.Dimensions
public import ConnectedDS.EntropyEstimate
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

@[expose] def Achieved (N l v : ℕ) : Prop :=
  ∃ E : Experiment N, E.Recognition ∧ E.Estimates (tagCost l) 1 1 (allowance v) 0

@[expose] def Separated (S : Scheme) (U : S.Values) (N : ℕ) (K : Type) [Fintype K] : Prop :=
  ∀ m L : ℕ, m ≤ N → L ≤ N →
    ∃ d H ε, (S.law U).Bound d H ∧ 0 ≤ (ε:ℝ) ∧
      Fintype.card K * ε ≤ exp (-1*N*√(log N)) ∧
      Sample.Separates K (S.law U) m L d H ε

theorem order_trial (e : Dimensions N k n (Fintype.card (Cells.Site S.B R)) (Fintype.card W) v) :
    Fintype.card (TrialSpace n (centres k)) + Fintype.card (Mount S.B R W) = N := by
  unfold TrialSpace Mount WithPaths
  rw [card_vertex,Fintype.card_fin,Fintype.card_sum,Fintype.card_sum,Fintype.card_sum]
  linarith only [e.exact_order]

theorem blocks_fit (e : Dimensions N k n (Fintype.card (Cells.Site S.B R)) (Fintype.card W) v) :
    S.B ≤ N := by
  have h := e.room
  rw [site_card] at h
  have he : S.B ≤ S.B*(11+16*Fintype.card R) := Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem achieve {T : S.Machine (Tags l) R D} {H : Cells.Reader W (Tags l) R D S.q}
    {A C : Finset (Exterior n (centres k) l)}
    (e : Dimensions N k n (Fintype.card (Cells.Site S.B R)) (Fintype.card W) v)
    (hf : Families n (centres k) l (reach k) A C) (hp : Prepared T H C)
    (hc : Encodes T U) (hs : S.Separated U N (Tags l))
    (few : (((Fintype.card (Cells.Site S.B R)+1) ^ (Fintype.card (Code R D S.q))^2 : ℕ):ℝ)
      ≤ exp N) : Achieved N l v :=
  ⟨trial U T H A C (order_trial e),hp.recognize hc hf (order_trial e),
    trial_estimate hf (order_trial e) e.enough e.gap few hs⟩

end Scheme
end ConnectedDS
