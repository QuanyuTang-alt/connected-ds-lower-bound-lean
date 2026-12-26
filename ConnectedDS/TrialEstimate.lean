module

public import ConnectedDS.TrialSetup
public import ConnectedDS.Sampling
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

set_option synthInstance.maxSize 1024

@[expose] def tagCost (l : ℕ) : ℝ := ((16*l+7 : ℕ):ℝ)

theorem trial_estimate {u : ℝ} (he : Families n r l z A C)
    (hn : Fintype.card (TrialSpace n r) + Fintype.card (Mount S.B R W) = N)
    (hh : r < n) (gap : (N:ℝ) - ((n-r:ℕ):ℝ) ≤ u*N/√(log N))
    (few : (((Fintype.card (Cells.Site S.B R)+1) ^ (Fintype.card (Code R D d))^2 : ℕ):ℝ)
      ≤ exp N)
    (hs : ∀ m L : ℕ, m ≤ N → L ≤ N →
      ∃ d H ε, (S.law U).Bound d H ∧ 0 ≤ (ε:ℝ) ∧
        Fintype.card (Tags l) * ε ≤ exp (-1*N*√(log N)) ∧
        Sample.Separates (Tags l) (S.law U) m L d H ε) :
    (trial U T H A C hn).Estimates (tagCost l) 1 1 u 0 := by
  have hv : n ≤ N := by
    unfold TrialSpace at hn;rw [card_vertex,Fintype.card_fin] at hn;omega
  let _ : Nonempty (S.Outcome U) := outcome_nonempty U
  unfold trial
  refine estimated hn (by omega) (by omega) gap he.count (he.comparison hv) ?_
    (hs _ _ (by omega) (by omega))
  rw [number_size,one_mul]
  exact few

end Scheme
end ConnectedDS
