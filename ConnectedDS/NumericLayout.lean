module

public import ConnectedDS.CliqueVolume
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

variable {H : Type} [Fintype H] {p : H → ℕ}

namespace Sizes
variable (s : Sizes x n r (Fintype.card H))
include s

theorem room : Room n (x^1950) (x^1030) (x^1050) (Fintype.card H) := by
  have h := s.high
  exact ⟨h.le (h.c 1) (h.dn 1950),h.le (((h.c 100).mul s.uk).mul (h.up 1950)) s.dn,
    h.le ((h.c 100).mul (h.up 1950)) s.dn,(h.up 1030).ge,
    h.le (h.plus (h.up 1030) ((h.c 4).mul s.uk)) (h.dn 1050),h.le (h.up 1050) (s.dn.div (h.c 4))⟩

theorem margin :
    4*(10*n/(x^1950)^2) + Fintype.card H * (2/(x^1730/4)) + 4/x^1950 < 1/(2*x^1710) := by
  have h := s.high
  have := s.pos
  have ha := (h.c 4).mul s.rough
  have hb := s.uk.mul ((h.c 2).div ((h.dn 1730).div (h.c 4)))
  exact h.lt (h.plus (h.plus ha hb) ((h.c 4).div (h.dn 1950)))
    ((h.l 1).div ((h.c 2).mul (h.up 1710)))

variable (hf : ∀ i j, i ≠ j → 4*x^1680 ≤ |(p i:ℝ)-p j|)
include hf

theorem precision :
    Precision p n (x^1050) (x^1950) (x^1000) (x^1680) ((x^10)⁻¹) ((x^1674)⁻¹) := by
  have h := s.high
  exact ⟨h.le (h.c 200) (h.dn 1950),s.room.far,h.le (h.up 1050) ((h.dn 1950).div (h.c 4)),
    h.le (h.up 1000) (h.dn 1680),h.le ((h.c 100).mul (h.plus s.uk (h.c 1))) (h.dn 1680),
    h.le ((h.c 2).mul (h.up 1680)) (h.dn 1950),hf,
    h.le (s.uk.mul ((h.c 2).div (h.dn 1680))) (h.negd 1674),
    h.le (h.negu 1674) ((h.l 1).div (h.c 100)),h.le s.rough ((h.l 1).div (h.c 100)),
    h.le ((h.c 10).mul (h.plus (h.plus (h.negu 1674) s.rough) ((h.c 2).div (h.dn 1950))))
      (h.negd 10),h.le (h.negu 10) ((h.l 1).div (h.c 100))⟩

variable (hl : ∀ i, x^1950 ≤ (p i:ℝ))
    (hu : ∀ i, (p i:ℝ) ≤ x^1950+x^1734)
include hl hu

theorem layout : Layout p n (x^1950) (x^1030) (x^1000) := by
  have h := s.high
  refine ⟨(h.dn 1000).ge,h.lt (h.plus (h.up 1030) (h.up 1000)) (h.dn 1950),
    h.le ((h.c 10000).mul (h.up 1950)) s.dn,h.le (((h.c 4).mul s.uk).mul (h.up 1000)) (h.dn 1030),
    h.le (((h.c 10000).mul s.uk).mul
      (h.plus ((h.c 2).mul (h.up 1950)) ((h.c 2).mul (h.up 1000)))) s.dn,hl,
    fun i => ?_,fun i => ?_,fun i j hij => ?_⟩
  · linarith only [hu i,h.le (h.plus (h.up 1734) (h.up 1000)) (h.dn 1950)]
  · exact lt_of_le_of_lt (hu i) (h.lt (h.plus (h.up 1950) (h.up 1734)) ((h.dn 1000).pow 2))
  exact (h.le ((h.c 2).mul (h.up 1000)) ((h.l 4).mul (h.dn 1680))).trans (hf i j hij)

theorem setup {U : Type} {f : H → U} (ht : Paired p f (x^1710) (x^1730/4)) :
    Setup p f n (x^1030) (x^1050) (x^1950) (x^1000) (x^1680) ((x^10)⁻¹)
      ((x^1674)⁻¹) ((x^75)⁻¹) ((x^18)⁻¹) (volume p) (x^1710) (x^1730/4) := by
  have h := s.high
  refine ⟨s.layout hf hl hu,s.room,s.precision hf,ht,
    h.le ((h.c 2).mul ((h.up 1730).div (h.l 4))) (h.dn 1950),s.margin,s.limits hl ?_,
    h.le (h.up 1030) ((h.negd 10).mul (h.dn 1950)),fun i => ?_⟩
  · intro i
    exact (hu i).trans (add_le_add_right (h.le (h.up 1734) ((h.negd 75).mul (h.dn 1950))) _)
  linarith only [hu i,h.le (h.plus (h.up 1734) (h.up 1000))
    (((h.negd 75).mul (h.dn 1950)).div (h.c 8))]

end Sizes

end Reader
end ConnectedDS
