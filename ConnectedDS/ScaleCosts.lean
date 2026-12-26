module

public import ConnectedDS.InputScale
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

set_option exponentiation.threshold 512
namespace Input
open Border Krylov
variable {K L n a b x i j c : ℕ}

theorem Window.waste (h : Window n K) :
    bitsize K*(n+3*centres K)+Input.charge n (bitsize K)+2 ≤ centres K*(n-2*centres K) := by
  have h1 := h.space
  have h2 : 32*radix K ≤ centres K := by
    apply Nat.mul_le_mul_left
    simpa [seed] using Nat.pow_le_pow_right h.positive (by decide : 1 ≤ 300)
  have h3 := h.charge
  have hl := Nat.mul_le_mul h.log (by omega : n+3*centres K ≤ 2*n)
  have he := Nat.mul_le_mul_right (n-2*centres K) h2
  have hh : n ≤ 2*(n-2*centres K) := by omega
  have ht := Nat.mul_le_mul_left (radix K) hh
  have hp := Nat.mul_le_mul (h.positive.trans h.floor) h.positive
  linarith only [hl,h3,he,ht,hp]

theorem Window.units_cost (h : Window n K) :
    4*(Input.charge n (bitsize K)+1) ≤ cut K ^ 2 := by
  have he : n*radix K ≤ radix K^401 :=
    (Nat.mul_le_mul_right _ h.hi).trans_eq (pow_succ _ _).symm
  have h1 : 16*radix K^401 ≤ radix K^480 :=
    times_pow (le_trans (by decide) h.base) (by decide) h.positive
  have hp := Nat.mul_le_mul (h.positive.trans h.floor) h.positive
  rw [cut,← pow_mul,show 240*2=480 by decide]
  linarith only [h.charge,he,h1,hp]

theorem Window.norm_cost (h : Window n K) :
    Input.charge n (bitsize K)+4+(2*bitsize K+2)*(n+centres K)+1 ≤ reach K^2 := by
  have he : n*radix K ≤ radix K^401 :=
    (Nat.mul_le_mul_right _ h.hi).trans_eq (pow_succ _ _).symm
  have h1 : 16*radix K^401 ≤ radix K^402 :=
    times_pow (le_trans (by decide) h.base) (by decide) h.positive
  have hs := h.space
  have hl := h.log
  have hk := h.positive
  have hp := Nat.mul_le_mul (h.positive.trans h.floor) h.positive
  have h2 := Nat.mul_le_mul (by omega : 2*bitsize K+2 ≤ 4*radix K)
    (by omega : n+centres K ≤ 2*n)
  rw [reach,← pow_mul,show 201*2=402 by decide]
  linarith only [h.charge,he,h1,hp,h2]

theorem digits_large (hn : n ≤ 2^L) :
    (n^2)^(deficiency L+deficiency L+1) < 2^digits L := by
  let d := deficiency L+deficiency L+1
  have h1 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hn 2) d
  rw [← pow_mul (2:ℕ) L 2,← pow_mul (2:ℕ),mul_comm L 2] at h1
  exact h1.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))

theorem Window.count (h : Window n K) :
    2^n.choose 2 ≤ (unitSet n).card * 2^Input.charge n (bitsize K) := by
  have hr := h.room
  have he := (reserve_le _).trans ((ample h.large).trans h.floor)
  exact unit_count (by omega : n+2 ≤ 2^bitsize K) le_rfl he (digits_large (by omega))

theorem Window.condition (h : Window n K) :
    (unitSet n).card ≤ ((unitSet n).filter (fun G => Patterns.Uniform G (cut K))).card*2 := by
  have hr := h.room
  have he : 10*(bitsize K+1) ≤ cut K := by
    have h1 := h.log
    have h2 : 20*radix K ≤ radix K^240 := by
      simpa using times_pow (le_trans (by decide : 20 ≤ 100000000) h.base)
        (by decide : 1 < 240) h.positive
    have h3 := h.positive
    unfold cut
    omega
  exact conditioned_uniform (by omega : n+2 ≤ 2^bitsize K) he h.units_cost h.count

end Input
end ConnectedDS
