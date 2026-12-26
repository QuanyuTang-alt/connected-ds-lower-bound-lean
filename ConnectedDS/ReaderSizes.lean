module

public import ConnectedDS.RecoverPorts
public import ConnectedDS.PowerBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Finset Real
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Reader

variable {x n r k : ℝ}

/-- The number of columns is r, the number of cliques is k, the final order is n. -/
structure Sizes (x n r k : ℝ) : Prop where
  high : High x
  lower : x^2000 ≤ n
  upper : n ≤ x^2001
  ports : 0 ≤ r
  few : r ≤ x
  count : 0 ≤ k
  cliques : k ≤ x^4

@[expose] def spacing (x r : ℝ) := (r+1)*x^1730/(8*x^1950)

namespace Sizes
variable (s : Sizes x n r k)
include s

theorem pos : 0 < x := s.high.pos
theorem un : Up x n 2001 :=
  ⟨s.pos,(pow_pos s.pos _).le.trans s.lower,s.upper.trans (s.high.up 2001).le⟩
theorem dn : Down x n 2000 :=
  ⟨s.pos,(s.high.dn 2000).le.trans s.lower⟩
theorem ur : Up x r 1 := ⟨s.pos,s.ports,by rw [zpow_one]; exact s.few⟩
theorem uk : Up x k 4 :=
  ⟨s.pos,s.count,s.cliques.trans (s.high.up 4).le⟩

theorem dist : Down x (spacing x r) (-221) := by
  have h := s.high
  have hr : Down x (r+1) 0 := ⟨s.pos,by rw [zpow_zero];linarith [s.ports]⟩
  have := s.pos
  exact (hr.mul (h.dn 1730)).div ((h.c 8).mul (h.up 1950))

theorem fit : Fit (x^1950) (x^1680) ((x^1674)⁻¹) ((x^14)⁻¹) := by
  have h := s.high
  exact ⟨h.le (h.c 1) (h.dn 1950), (h.negd 14).ge, h.le (h.negu 14) ((h.l 1).div (h.c 100)),
    (h.negu 1674).ge, h.le ((h.c 100).mul (h.negu 1674)) (h.negd 14),
    h.le (h.c 1) (h.dn 1680),
    h.le (((h.c 16).mul (h.up 1680)).mul ((h.negu 1674).pow 2)) ((h.negd 14).mul (h.dn 1950))⟩

theorem rough : Up x (10*n/(x^1950)^2) (-1898) := by
  have h := s.high
  exact ((h.c 10).mul s.un).div ((h.dn 1950).pow 2)

theorem gain_bound : Up x (gain r (x^3)) 11 := by
  have h := s.high
  have hr := h.plus s.ur (h.c 1)
  have hu := (((h.c 5).mul hr).mul (h.up 3)).mul ((h.c (51*2000^50)).mul ((h.c 20).mul hr))
  exact ⟨s.pos,hu.ge,hu.le.trans (zpow_le_zpow_right₀ h.one.le (by decide))⟩

theorem remote : 16*expense (x^1950) n ((x^1674)⁻¹) (x^2) ≤ (x^14)⁻¹*x^1950 := by
  have h := s.high
  have ua := ((h.c 16).mul (h.up 2)).div ((h.dn 1950).pow 2)
  have ub := (((h.c 16).mul (h.up 1950)).mul (h.negu 1674)).mul (s.rough.pow 2)
  exact h.le ((h.c 16).mul (((h.c 4).mul (s.un.pow 2)).mul (h.plus ua ub)))
    ((h.negd 14).mul (h.dn 1950))

theorem remainder : tolerance n (x^1050) (x^1950) 48 ≤ (x^40000)⁻¹ := by
  have h := s.high
  have hu := ((h.c 4).mul s.un).div (h.dn 1950)
  have hv := ((h.c 2).mul (h.up 1050)).div (h.dn 1950)
  have hw := s.un.mul ((hv.pow 49).mul (h.c 8))
  exact h.le ((hu.pow 2).mul (h.plus hw hw)) (h.negd 40000)

theorem calibration :
    Calibration n (x^1050) (x^1950) (x^1680) ((x^1674)⁻¹) ((x^14)⁻¹) (x^2) r
      (x^3) (spacing x r) ((x^40000)⁻¹) := by
  have h := s.high
  refine ⟨s.fit,h.le ((h.c 16).mul (h.up 2)) ((h.negd 14).mul (h.dn 1950)),s.remote,
    (h.up 1050).ge,(h.negu 40000).ge,s.remainder,
    h.le (((h.c 2).mul s.gain_bound).mul (h.negu 14)) (h.l 1),?_⟩
  have ha := ((h.up 1950).pow 10).mul ((h.up 1950).mul (h.up 1680))
  have hb := (h.c 51).mul (((h.c 3).div s.dist).pow 50)
  have hc := ((h.c 2).mul s.gain_bound).mul (h.negu 40000)
  exact h.lt (ha.mul (hb.mul hc)) (h.l 1)

end Sizes

end Reader
end ConnectedDS
