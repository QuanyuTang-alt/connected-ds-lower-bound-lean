module

public import Mathlib.Analysis.Real.Sqrt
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

variable {x y a b : ℝ} {i j : ℤ}

/-- Exponent bookkeeping for the finite size inequalities of the reader. -/
structure High (x : ℝ) : Prop where
  huge : (10:ℝ)^180 ≤ x

structure Up (x a : ℝ) (i : ℤ) : Prop where
  pos : 0 < x
  ge : 0 ≤ a
  le : a ≤ x^i

structure Down (x a : ℝ) (i : ℤ) : Prop where
  pos : 0 < x
  le : x^i ≤ a

theorem Down.ge (h : Down x a i) : 0 < a := (zpow_pos h.pos i).trans_le h.le

namespace High
variable (h : High x)
include h

theorem two : 2 ≤ x := le_trans (by norm_num) h.huge
theorem one : 1 < x := lt_of_lt_of_le (by norm_num) h.two
theorem pos : 0 < x := zero_lt_one.trans h.one

theorem le (u : Up x a i) (v : Down x b j) (e : i ≤ j := by decide) : a ≤ b :=
  (u.le.trans (zpow_le_zpow_right₀ h.one.le e)).trans v.le

theorem lt (u : Up x a i) (v : Down x b j) (e : i < j := by decide) : a < b :=
  lt_of_le_of_lt u.le ((zpow_lt_zpow_right₀ h.one e).trans_le v.le)

theorem c (v : ℝ) (a : 0 ≤ v := by norm_num) (b : v ≤ 10^180 := by norm_num) :
    Up x v 1 := ⟨h.pos,a,by rw [zpow_one]; exact b.trans h.huge⟩

theorem l (v : ℝ) (a : 1 ≤ v := by norm_num) : Down x v 0 :=
  ⟨h.pos,by rw [zpow_zero]; exact a⟩

theorem up (r : ℕ) : Up x (x^r) (r:ℤ) :=
  ⟨h.pos,pow_nonneg h.pos.le _,by rw [zpow_natCast]⟩

theorem dn (r : ℕ) : Down x (x^r) (r:ℤ) := ⟨h.pos,by rw [zpow_natCast]⟩

theorem self : Up x x 1 := ⟨h.pos,h.pos.le,by rw [zpow_one]⟩
theorem base : Down x x 1 := ⟨h.pos,by rw [zpow_one]⟩

theorem plus (u : Up x a i) (v : Up x b j) : Up x (a+b) (max i j+1) := by
  refine ⟨h.pos,add_nonneg u.ge v.ge,?_⟩
  have h1 := u.le.trans (zpow_le_zpow_right₀ h.one.le (le_max_left i j))
  have h2 := v.le.trans (zpow_le_zpow_right₀ h.one.le (le_max_right i j))
  rw [zpow_add₀ h.pos.ne',zpow_one]
  linarith [mul_le_mul_of_nonneg_left h.two (zpow_pos h.pos (max i j)).le]

end High

theorem Up.mul (u : Up x a i) (v : Up x b j) : Up x (a*b) (i+j) :=
  ⟨u.pos,mul_nonneg u.ge v.ge,(mul_le_mul u.le v.le v.ge
    (zpow_pos u.pos i).le).trans_eq (zpow_add₀ u.pos.ne' i j).symm⟩

theorem Down.mul (u : Down x a i) (v : Down x b j) : Down x (a*b) (i+j) :=
  ⟨u.pos,by rw [zpow_add₀ u.pos.ne'];exact mul_le_mul u.le v.le (zpow_pos u.pos j).le u.ge.le⟩

theorem Up.div (u : Up x a i) (v : Down x b j) : Up x (a/b) (i-j) :=
  ⟨u.pos,div_nonneg u.ge v.ge.le,by
    rw [zpow_sub₀ u.pos.ne'];exact div_le_div₀ (zpow_pos u.pos _).le u.le (zpow_pos u.pos _) v.le⟩

theorem Down.div (u : Down x a i) (v : Up x b j) (hb : 0 < b := by positivity) :
    Down x (a/b) (i-j) :=
  ⟨u.pos,by rw [zpow_sub₀ u.pos.ne'];exact div_le_div₀ u.ge.le u.le hb v.le⟩

theorem Up.pow (u : Up x a i) (r : ℕ) : Up x (a^r) (i*r) :=
  ⟨u.pos,pow_nonneg u.ge _,by
    rw [zpow_mul,zpow_natCast];exact pow_le_pow_left₀ u.ge u.le _⟩

theorem Down.pow (u : Down x a i) (r : ℕ) : Down x (a^r) (i*r) :=
  ⟨u.pos,by rw [zpow_mul,zpow_natCast];exact pow_le_pow_left₀ (zpow_pos u.pos _).le u.le _⟩

theorem Down.inv (u : Down x a i) : Up x a⁻¹ (-i) :=
  ⟨u.pos,inv_nonneg.mpr u.ge.le,by rw [zpow_neg];exact inv_anti₀ (zpow_pos u.pos _) u.le⟩

theorem Up.inv (u : Up x a i) (ha : 0 < a := by positivity) : Down x a⁻¹ (-i) :=
  ⟨u.pos,by rw [zpow_neg];exact inv_anti₀ ha u.le⟩

theorem High.negu (h : High x) (r : ℕ) : Up x (x^r)⁻¹ (-(r:ℤ)) := (h.dn r).inv
theorem High.negd (h : High x) (r : ℕ) : Down x (x^r)⁻¹ (-(r:ℤ)) :=
  (h.up r).inv (pow_pos h.pos _)

end Reader
end ConnectedDS
