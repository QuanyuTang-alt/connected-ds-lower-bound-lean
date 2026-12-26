module

public import ConnectedDS.RoleCount
public import ConnectedDS.SchemeSize
import Mathlib.Tactic.GCongr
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

open PathPoly QuaternionWord Multiplex
variable [Fintype K] [DecidableEq K]
set_option linter.unusedSectionVars false

set_option synthInstance.maxSize 1024
theorem site_le (S : Scheme) :
    Fintype.card (Site S.B (S.Roles K)) ≤ (11+16*volume K)*S.r := by
  rw [site_card,r]
  have := S.q_pos
  calc
    _ ≤ S.B*(11*S.q+16*(volume K*S.q)) := by gcongr;omega;exact roles_le _
    _ = _ := by ring

theorem code_est {r c q : ℕ} (hr : r ≤ q^2) (hc : c ≤ q^3) (hq : 2000 ≤ q) :
    4*(11+r) + 4*(11+r)*q + 768*r + 4*c + 4*c*r + 2*c^2 ≤ q^7 := by
  calc
    _ ≤ 4*(11+q^2) + 4*(11+q^2)*q + 768*q^2 + 4*q^3 + 4*q^3*q^2 + 2*(q^3)^2 := by gcongr
    _ ≤ 2000*q^6 := by
      have hp : 0 < q := by omega
      have h0 : 1 ≤ q^6 := Nat.one_le_pow _ _ hp
      have h1 : q ≤ q^6 := Nat.le_self_pow (by decide) _
      have h2 : q^2 ≤ q^6 := Nat.pow_le_pow_right hp (by decide)
      have h3 : q^3 ≤ q^6 := Nat.pow_le_pow_right hp (by decide)
      have h5 : q^5 ≤ q^6 := Nat.pow_le_pow_right hp (by decide)
      linarith
    _ ≤ _ := by rw [show q^7 = q*q^6 by ring];gcongr

theorem code_le (S : Scheme) (hv : volume K ≤ S.q) (hq : 2000 ≤ S.q) :
    Fintype.card (Code (S.Roles K) (S.Keys K) S.q) ≤ S.q^7 := by
  rw [code_card]
  apply code_est _ _ hq
  · exact (roles_le S).trans ((Nat.mul_le_mul_right _ hv).trans_eq (sq _).symm)
  · exact (keys_le S).trans ((Nat.mul_le_mul_right _ hv).trans_eq (by ring))

theorem marks_le (S : Scheme) (hv : volume K ≤ S.q) (hq : 2000 ≤ S.q) :
    Fintype.card (K ⊕ Extra (S.Roles K) (S.Keys K) S.q) ≤ S.q^8 := by
  have hk : Fintype.card K ≤ S.q := by unfold volume at hv;omega
  have he := code_le S hv hq
  unfold Extra
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin]
  have hp : S.q ≤ S.q^7 := Nat.le_self_pow (by decide) _
  have hh : 3*S.q^7 ≤ S.q^8 := by rw [pow_succ' _ 7];gcongr;omega
  omega

open Real
variable {N : ℕ}
theorem Rounded.blocks (h : S.Rounded N) (hn : (1:ℝ) < N) : 2 ≤ S.B := by
  have ht := (h.length_bounds hn).1
  have hh := h.q_width hn
  have hw := width_ge_one hn
  by_contra! he
  have he' : (S.B : ℝ) ≤ 1 := by exact_mod_cast (by omega : S.B ≤ 1)
  rw [r,Nat.cast_mul] at ht
  nlinarith [Nat.cast_nonneg (α := ℝ) S.q]

theorem Rounded.addressable (h : S.Rounded N) (hl : 11000000 ≤ log N)
    (hn : (1:ℝ) < N) (hb : S.B ≤ N) : S.B < 2^S.q := by
  have hg : (1024:ℝ) ≤ S.g := by exact_mod_cast h.alphabet hl
  have h1 : (S.g:ℝ) ≤ (S.g:ℝ)^4 := le_self_pow₀ (by linarith) (by decide)
  have h2 : (1024:ℝ)^3 ≤ (S.g:ℝ)^3 := by gcongr
  have h3 : (S.g:ℝ)^4 * (S.g:ℝ)^3 ≤ (S.q:ℝ) := by
    rw [q_eq,Nat.cast_pow,← pow_add]
    exact pow_le_pow_right₀ (by linarith) (by decide)
  have ht : (N:ℝ) < (2:ℝ)^S.q := by
    rw [← log_lt_log_iff (by positivity) (by positivity),log_pow]
    nlinarith only [h.log_lower (by linarith),hg,h1,
      log_le_sub_one_of_pos (by linarith : (0:ℝ) < S.g),h3,
      mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (S.g:ℝ)^4),
      mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg S.q)]
  exact lt_of_le_of_lt hb (by exact_mod_cast ht)

end Scheme
end ConnectedDS
