module

public import ConnectedDS.TrialPlan
public import ConnectedDS.UnitCount
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Input
open Border Krylov
variable {K L n a b x i j c : ℕ}

@[expose] def radix (K : ℕ) := 2^K
@[expose] def bitsize (K : ℕ) := 400*K+4
@[expose] def seed (K : ℕ) := (radix K)^300
@[expose] def centres (K : ℕ) := 32*seed K
@[expose] def cut (K : ℕ) := (radix K)^240
@[expose] def reach (K : ℕ) := (radix K)^201

@[expose] def deficiency (L : ℕ) := 10*(L+1)
@[expose] def digits (L : ℕ) := 2*L*(deficiency L+deficiency L+1)+1
@[expose] def reserve (L : ℕ) := overhead (deficiency L) (digits L)
@[expose] def charge (n L : ℕ) := 1+n*(reserve L+L)

structure Window (n K : ℕ) : Prop where
  large : 100 ≤ K
  lo : (radix K)^399 ≤ n
  hi : n ≤ (radix K)^400

theorem times_pow (hc : c ≤ x) (h : i < j) (hx : 1 ≤ x) : c*x^i ≤ x^j :=
  calc
    _ ≤ x*x^i := Nat.mul_le_mul_right _ hc
    _ = x^(i+1) := (pow_succ' _ _).symm
    _ ≤ x^j := Nat.pow_le_pow_right hx h

theorem reserve_le (L : ℕ) : reserve L ≤ 100000000*(L+1)^3 := by
  unfold reserve overhead extra digits deficiency
  linarith only [show 0 ≤ L by omega,show 0 ≤ L^2 by omega,show 0 ≤ L^3 by omega]

theorem ample (h : 100 ≤ K) : 100000000*(bitsize K+1)^3 ≤ radix K := by
  induction K, h using Nat.le_induction with
  | base => norm_num [bitsize,radix]
  | succ K h ih =>
    have hh : 4*(bitsize (K+1)+1) ≤ 5*(bitsize K+1) := by unfold bitsize;omega
    have he := Nat.pow_le_pow_left hh 3
    rw [mul_pow,mul_pow] at he
    rw [radix,pow_succ 2 K]
    unfold radix at ih
    omega

theorem Window.base (h : Window n K) : 100000000 ≤ radix K :=
  le_trans (by norm_num : 100000000 ≤ 2^100) (Nat.pow_le_pow_right (by norm_num) h.large)

theorem Window.log (h : Window n K) : bitsize K ≤ radix K := by
  have hh := ample h.large
  have he := Nat.pow_le_pow_right (show 0 < bitsize K+1 by omega) (by decide : 1 ≤ 3)
  rw [pow_one] at he
  omega

theorem Window.positive (h : Window n K) : 1 ≤ radix K := (by decide : 1 ≤ 100000000).trans h.base

theorem Window.floor (h : Window n K) : radix K ≤ n :=
  (show radix K ≤ radix K^399 by
    simpa using Nat.pow_le_pow_right h.positive (by decide : 1 ≤ 399)).trans h.lo

theorem Window.space (h : Window n K) : 4*centres K ≤ n := by
  unfold centres seed
  rw [← mul_assoc]
  apply le_trans _ h.lo
  exact times_pow (le_trans (by decide) h.base) (by decide) h.positive

theorem Window.work (h : Window n K) : bitsize K*(3*centres K) ≤ n := by
  have hh := Nat.mul_le_mul_right (3*centres K) h.log
  apply hh.trans
  unfold centres seed
  rw [show radix K * (3*(32*radix K^300)) = 96*radix K^301 by ring]
  exact (times_pow (le_trans (by decide) h.base) (by decide) h.positive).trans h.lo

theorem Window.room (h : Window n K) : n+3*centres K+2 ≤ 2^(bitsize K) := by
  have hh := h.space
  have h1 := h.base.trans h.floor
  have h2 := h.hi
  rw [bitsize,pow_add,Nat.mul_comm 400 K,pow_mul]
  unfold radix at h1 h2
  omega

theorem Window.charge (h : Window n K) : Input.charge n (bitsize K) ≤ 3*n*radix K := by
  have hs := (reserve_le _).trans (ample h.large)
  have hn := h.positive.trans h.floor
  have h1 := h.log
  unfold Input.charge
  nlinarith [h.positive,Nat.mul_le_mul_left n (Nat.add_le_add hs h1)]

end Input
end ConnectedDS
