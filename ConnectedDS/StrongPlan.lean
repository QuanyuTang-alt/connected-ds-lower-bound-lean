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

theorem Window.degree (h : Window n K) : order (freq K)+1 ≤ radix K^10 := by
  have he : freq K = 32*radix K^2 := by
    rw [freq,pow_add,Nat.mul_comm 2 K,pow_mul,mul_comm]
    rfl
  let x := radix K
  have hx : 1 ≤ x := h.positive
  have hh : 5000000*x^8 ≤ x^10 := times_pow (le_trans (by decide) h.base) (by decide) hx
  have h1 := Nat.pow_le_pow_right hx (by decide : 2 ≤ 8)
  have h2 := Nat.one_le_pow 8 x hx
  rw [he,order,size,sep]
  change 32*x^2+1+(32*x^2+4*(32*x^2)^4)+1 ≤ x^10
  rw [mul_pow,← pow_mul,show 2*4 = 8 by decide]
  omega

theorem simple_plan (hx : 100 ≤ x) (hL : L ≤ x) (hn : x^399 ≤ n) (hu : n ≤ 2^L)
    (hq : order a+1 ≤ x^10) :
    Enough 7 L a (x^240) n (32*x^300) (x^300) ∧
      2*(7+L*sep a+1+(L+L)+L+sep a)+sep a ≤ x^300 := by
  have hp : 1 ≤ x := by omega
  have h1 : x ≤ x^10 := by simpa using Nat.pow_le_pow_right hp (by decide : 1 ≤ 10)
  have h2 := Nat.pow_le_pow_right hp (by decide : 10 ≤ 11)
  have h3 := Nat.pow_le_pow_right hp (by decide : 11 ≤ 251)
  have h4 := Nat.pow_le_pow_right hp (by decide : 251 ≤ 311)
  have h5 : 100*x^251 ≤ x^300 := times_pow hx (by decide) hp
  have h6 : 100*x^311 ≤ x^399 := times_pow hx (by decide) hp
  have h7 := Nat.pow_le_pow_right hp (by decide : 250 ≤ 251)
  have hA : size a+1 ≤ x^10 := by unfold order at hq;omega
  have hs : sep a ≤ x^10 := by unfold size at hA;omega
  have hq' : a+1 ≤ x^10 := by unfold order at hq;omega
  have ho : order a ≤ x^10 := by omega
  have hB (i : ℕ) (hi : i ≤ x^10) : L*i ≤ x^11 :=
    (Nat.mul_le_mul hL hi).trans_eq (pow_succ' x 10).symm
  have hC := hB (order a+1) hq
  have hD := hB (size a+1) hA
  have hE := hB (sep a) hs
  have hF : order a*x^240 ≤ x^250 :=
    (Nat.mul_le_mul_right _ ho).trans_eq (pow_add x 10 240).symm
  have hG : L*(size a*x^240) ≤ x^251 := by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (hB _ (by omega))).trans_eq (pow_add x 11 240).symm
  have hH : L*(order a+1)*(32*x^300) ≤ 32*x^311 := by
    rw [mul_left_comm,← mul_assoc]
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hC).trans_eq (pow_add x 11 300).symm)
  constructor
  · exact ⟨hu,by omega,by omega,by omega,by omega⟩
  · omega

theorem Window.plan (h : Window n K) :
    Plan n (centres K) (cut K) (seed K) (6*seed K) (bitsize K) K := by
  have hr := h.room
  have hh := simple_plan ((by decide : 100 ≤ 100000000).trans h.base) h.log h.lo
    (by omega : n ≤ 2^(bitsize K)) h.degree
  have hl := h.large
  have ht : cut K ≤ seed K := Nat.pow_le_pow_right h.positive (by decide : 240 ≤ 300)
  refine ⟨by omega,le_rfl,by omega,by omega,by omega,?_,hh.1,hh.2⟩
  unfold centres
  omega

end Input
end ConnectedDS
