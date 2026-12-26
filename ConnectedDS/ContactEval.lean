module

public import ConnectedDS.Contact
public import ConnectedDS.CoefficientLists
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Filter Polynomial
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace PathPoly

/-- Substitution actually supplied by a single list pair. -/
@[expose] def value (s : List ℤ) (j r : ℕ) (z : ℤ) (t : ℝ) :=
  ev t ((contact s j r).num z) / ev t (contact s j r).den

@[expose] def sumEntries (s : List ℤ) (j r : ℕ) (z : ℤ) (t : ℝ) :=
  ev t (K s.tail) / ev t (K s) + ev t (K s.tail.tail) / ev t (K s.tail) +
  (2 * (ev t (P j r) / ev t (Q j r)) +
    2 * ((ev t T ^ (2*r-1) / ev t (Q j r)) * z))

theorem value_eq (s : List ℤ) (j r : ℕ) (z : ℤ) (hr : 0 < r) :
    ∀ᶠ t : ℝ in atTop, value s j r z t = ev t U * ev t tau / 16 * sumEntries s j r z t := by
  filter_upwards [eventually_ev_ne (monic_K s).ne_zero,
    eventually_ev_ne (monic_K s.tail).ne_zero, eventually_ev_ne (monic_Q j r).ne_zero,
    eventually_ev_ne tau_monic.ne_zero] with t hk hl hq ht
  have he : ev t T ^ (2*r) = ev t T ^ (2*r-1) * ev t T := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ 2*r)]
  have hT : ev t T = 16 * ev t tau ^ 2 := by rw [T,map_mul,map_pow,ev_C]; norm_num
  simp only [value, sumEntries, Pole.num, Pole.slope, Pole.den, contact,
    fixedPart, varying, base, D, V, map_add, map_mul, map_pow, ev_C,
    Int.cast_ofNat, he]
  rw [hT]
  field_simp
  ring

end PathPoly
end ConnectedDS
