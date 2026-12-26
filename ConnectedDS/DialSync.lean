module

public import ConnectedDS.ClockGaps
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

variable {K : Type} [Fintype K] [DecidableEq K] {x n : ℝ}
namespace Dial
variable {p : Spot K → ℕ} {α : Spot K → ℝ} {i j : K} {a b : Row K}

structure Sync (p : Spot K → ℕ) (α : Spot K → ℝ) (x n : ℝ) : Prop extends Clock p x where
  samples : Samples p α n (x^1050) (x^1950) ((x^10)⁻¹)
  params : Sizes x n (Fintype.card K) (Fintype.card (Spot K))

namespace Sync
variable (s : Sync p α x n)
include s

theorem fine (l : Spot K) : (p l:ℝ) ≤ α l ∧ α l ≤ p l + (2:ℝ) := by
  have h := s.high
  obtain ⟨ha,hb⟩ := abs_le.mp (s.samples.fine l)
  constructor <;> linarith only [ha,hb,h.le (h.negu 10) (h.l 1)]

theorem floor (l : Spot K) : x^1950 ≤ α l := (s.toClock.low l).trans (s.fine l).1

theorem distance (a : Row K) (i j : K) (hne : j ≠ i) (hj : p (a,j) ≤ p (a,i)) :
    0 < α (a,i) - p (a,j) ∧ α (a,i) - p (a,j) ≤ x^1683 := by
  have h := s.high
  have hx := h.pos
  have hu := s.fine (a,i)
  have hw := s.toClock.far (a,i) (a,j) (by simp [hne.symm])
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hj))] at hw
  have hg := s.toClock.row_gap a i j
  rw [mul_sub] at hg
  have hd : 0 ≤ x^1680*hand a.1.2 j := by positivity
  constructor
  · linarith only [hw,hu.1,(h.dn 1680).ge]
  linarith only [hd,hg,hu.2,s.toClock.tick a.1.2 i,h.le (h.plus (h.up 1682) (h.c 2)) (h.dn 1683)]

theorem separate : Separate p α (x^1710/4) (x^1683) n (x^1950) := by
  have h := s.high
  have hx := s.high.pos
  have ha := ((h.c 2).mul s.params.uk).mul ((h.c 2).div ((h.dn 1710).div (h.c 4)))
  refine ⟨by positivity,(h.dn 1683).ge,fun a i j hij => s.distance a i j hij.symm,
    fun a i => (h.le ((h.c 2).mul (h.up 1683)) (h.dn 1950)).trans (s.floor _),
    fun a i b j hb => ?_,fun a i =>
      (h.le ((h.up 1710).div (h.l 4)) (h.dn 1950)).trans (s.floor _),
    h.lt (h.plus ha ((h.c 8).mul s.params.rough)) ((h.l 1).div ((h.c 2).mul (h.up 1683)))⟩
  have hw := s.toClock.rows hb.symm i j
  obtain ⟨h1,h2⟩ := s.fine (a,i)
  apply le_abs.mpr
  rcases le_abs.mp hw with hh|hh
  · exact Or.inl (by linarith only [h1,hh,(h.up 1710).ge])
  exact Or.inr (by linarith only [h2,hh,h.le (h.c 8) (h.dn 1710)])

theorem first (a : Row K) (ha : a ≠ firstRow K) (i j : K) :
    x^1710/2 ≤ (p (a,j):ℝ)-p (firstRow K,i) := by
  by_cases he : a.1 = (firstRow K).1
  · obtain ⟨a,b⟩ := a
    change a = (firstRow K).1 at he
    subst a
    cases b
    · exact (ha rfl).elim
    exact s.toClock.next _ i j
  have h0 : phase (firstRow K).1 = 0 := by simp [phase,firstRow,code]
  have h1 : phase (firstRow K).1 < phase a.1 :=
    lt_of_le_of_ne (by rw [h0];exact Nat.zero_le _) (phase_inj.ne (Ne.symm he))
  exact (div_le_div_of_nonneg_right (s.high.le (s.high.up 1710) (s.high.dn 1730))
    (by norm_num)).trans (s.toClock.across h1 i j)

theorem ordered : Ordered p α (firstRow K) (x^1680) (x^1734) n (x^1950) := by
  have h := s.high
  have hx := h.pos
  refine ⟨(h.dn 1680).ge,h.le (h.up 1680) (h.dn 1734),
    fun i => (s.samples.mid _).tpos,fun a ha i j => ?_,fun a i j hij hle => ?_,
    h.lt ((h.c 8).mul s.params.rough) ((h.dn 1680).div ((h.up 1734).pow 2))⟩
  · constructor
    · linarith only [(s.fine (firstRow K,i)).2,s.first a ha i j,h.lt (h.c 4) (h.dn 1710)]
    linarith only [s.floor (firstRow K,i),s.toClock.high_size (a,j)]
  rcases lt_or_gt_of_ne (num_inj.ne hij) with h1|h1
  · linarith only [s.toClock.advance a h1,(h.up 1680).ge]
  have hn : (p (firstRow K,i):ℝ) ≤ p (firstRow K,j) := by exact_mod_cast hle
  linarith only [s.toClock.advance (firstRow K) h1,(h.dn 1680).ge,hn]

theorem window (l : Spot K) : |x^1950 - α l| ≤ (x^14)⁻¹*x^1950/4 := by
  have h := s.high
  rw [abs_of_nonpos (sub_nonpos.mpr (s.floor l))]
  linarith only [(s.fine l).2,s.toClock.high_size l,h.le (h.up 1734)
    (((h.negd 14).mul (h.dn 1950)).div (h.c 4))]

theorem distinct (i : K) : ∃ a b, α (a,i)+1 ≤ α (b,i) := by
  let a : Row K := ((0,none),true)
  refine ⟨firstRow K,a,?_⟩
  have ha : a ≠ firstRow K := by simp [a,firstRow]
  linarith only [s.first a ha i i,(s.fine (firstRow K,i)).2,(s.fine (a,i)).1,
    s.high.le (s.high.c 6) (s.high.dn 1710)]

end Sync

end Dial

end Reader
end ConnectedDS
