module

public import ConnectedDS.DialClock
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

namespace Clock
variable (c : Clock p x)
include c

theorem across (ha : phase a.1 < phase b.1) (i j : K) :
    x^1730/2 ≤ (p (b,j):ℝ)-p (a,i) := by
  have h := c.high
  have hu : (phase a.1:ℝ) + 1 ≤ phase b.1 := by exact_mod_cast Nat.succ_le_of_lt ha
  linarith only [mul_le_mul_of_nonneg_right hu (h.up 1730).ge,
    h.le ((h.c 4).mul (h.up 1710)) (h.dn 1730),(c.bound a i).2,(c.bound b j).1]

theorem apart (ha : a.1 ≠ b.1) (i j : K) :
    x^1730/2 ≤ |(p (a,i):ℝ)-p (b,j)| := by
  rcases lt_or_gt_of_ne (phase_inj.ne ha) with hl|hl
  · exact le_abs.mpr (Or.inr (by linarith only [c.across (a := a) (b := b) hl i j]))
  exact le_abs.mpr (Or.inl (c.across (a := b) (b := a) hl j i))

theorem next (a : Fin 51 × Option K) (i j : K) :
    x^1710/2 ≤ (p ((a,true),j):ℝ)-p ((a,false),i) := by
  have h := c.high
  have hx := c.pos
  have ht : 0 ≤ x^1680 * hand a.2 j := by positivity
  simp only [c.time,ite_true,Bool.false_eq_true,ite_false]
  linarith only [ht,c.tick a.2 i,h.le ((h.c 2).mul (h.up 1682)) (h.dn 1710)]

theorem rows (ha : a ≠ b) (i j : K) :
    x^1710/2 ≤ |(p (a,i):ℝ)-p (b,j)| := by
  by_cases he : a.1 = b.1
  · obtain ⟨a,k⟩ := a
    obtain ⟨b,l⟩ := b
    change a = b at he
    subst b
    cases k <;> cases l
    · exact (ha rfl).elim
    · exact le_abs.mpr (Or.inr (by linarith only [c.next a i j]))
    · exact le_abs.mpr (Or.inl (c.next a j i))
    · exact (ha rfl).elim
  exact le_trans (div_le_div_of_nonneg_right (c.high.le (c.high.up 1710) (c.high.dn 1730))
    (by norm_num)) (c.apart he i j)

theorem row_gap (a : Row K) (i j : K) :
    (p (a,i):ℝ)-p (a,j) = x^1680*((hand a.1.2 i:ℝ)-hand a.1.2 j) := by
  rw [c.time,c.time];ring

theorem advance (a : Row K) (hij : num i < num j) :
    (p (a,i):ℝ) + 7*x^1680 ≤ p (a,j) := by
  have hl : (hand a.1.2 i:ℝ)+7 ≤ hand a.1.2 j := by exact_mod_cast hand_rise a.1.2 hij
  linarith only [c.row_gap a i j,mul_le_mul_of_nonneg_left hl (c.high.up 1680).ge]

theorem far (l m : Spot K) (hl : l ≠ m) :
    4*x^1680 ≤ |(p l:ℝ)-p m| := by
  have h := c.high
  by_cases he : l.1 = m.1
  · obtain ⟨a,i⟩ := l
    obtain ⟨b,j⟩ := m
    change a = b at he
    subst b
    have hj : j ≠ i := by rintro rfl;exact hl rfl
    rw [c.row_gap,abs_mul,abs_of_nonneg (h.up 1680).ge]
    linarith [mul_le_mul_of_nonneg_left (hand_apart a.1.2 hj) (h.up 1680).ge,(h.up 1680).ge]
  exact (h.le ((h.c 4).mul (h.up 1680)) ((h.dn 1710).div (h.c 2))).trans (c.rows he l.2 m.2)

theorem paired : Paired p Prod.snd (x^1710) (x^1730/4) := by
  have h := c.high
  refine ⟨h.le (h.c 2) (h.dn 1710), h.le (h.c 4) ((h.dn 1730).div (h.c 4)),?_⟩
  rintro ⟨⟨a,k⟩,i⟩
  refine ⟨((a,!k),i),by cases k <;> simp,rfl,?_,?_⟩
  · cases k <;> simp only [c.time,Bool.not_false,Bool.not_true,ite_true,Bool.false_eq_true,ite_false]
      <;> rw [abs_le] <;> constructor <;> linarith [(h.up 1710).ge]
  rintro ⟨⟨b,l⟩,j⟩ h1 h2 (he : i=j)
  have hab : a ≠ b := by
    rintro rfl
    subst j
    cases k <;> cases l <;> first | exact h1 rfl | exact h2 rfl
  exact le_trans (by linarith : 2*(x^1730/4) ≤ x^1730/2)
    (c.apart (a := (a,k)) (b := (b,l)) hab i j)

end Clock

end Dial

end Reader
end ConnectedDS
