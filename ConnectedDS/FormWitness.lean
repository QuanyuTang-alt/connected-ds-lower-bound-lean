module

public import ConnectedDS.FormParity
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Int
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace BinaryForm
variable {d p : ℕ} {u : ℤ}

theorem progression (hd : Odd d) (hu : IsUnit (u : ZMod d)) :
    ∃ x : ZMod (d*4), IsUnit x ∧ ∀ p : ℕ, (p : ZMod (d*4)) = x →
      (p : ZMod d) = -u ∧ p%4 = 3 := by
  have hc : d.Coprime 4 := hd.coprime_two_right.pow_right 2
  let e := ZMod.chineseRemainder hc
  let y : ZMod d × ZMod 4 := (-u,-1)
  have hy : IsUnit y := Prod.isUnit_iff.mpr ⟨hu.neg,isUnit_neg_one⟩
  refine ⟨e.symm y,hy.map e.symm,fun p hp => ?_⟩
  have ht := congrArg e hp
  rw [map_natCast,e.apply_symm_apply] at ht
  have h1 : (p : ZMod 4) = -1 := congrArg Prod.snd ht
  have h2 := congrArg ZMod.val h1
  rw [ZMod.val_natCast] at h2
  exact ⟨congrArg Prod.fst ht,h2.trans (by decide)⟩

theorem plus_minus {p : ℕ} {d : ℕ} {b : ℤ}
    (h : (b : ZMod p)*(b : ZMod p) = d ∨ (b : ZMod p)*(b : ZMod p) = -(d : ZMod p)) :
    ∃ c : ℤ, |(p:ℤ)*c - b*b| = d := by
  rcases h with h | h
  · have hd : (p : ℤ) ∣ b*b-d :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; rw [h,sub_self])
    obtain ⟨c,hc⟩ := hd
    exact ⟨c,by rw [← hc,show b*b-d-b*b = -(d:ℤ) by ring,abs_neg,abs_of_nonneg (by omega)]⟩
  · have hd : (p : ℤ) ∣ b*b+d :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; rw [h,neg_add_cancel])
    obtain ⟨c,hc⟩ := hd
    exact ⟨c,by rw [← hc,show b*b+d-b*b = (d:ℤ) by ring,abs_of_nonneg (by omega)]⟩

theorem matching {a b c : ℤ} (hu : IsUnit (u : ZMod d)) (ha : (a : ZMod d) = -u)
    (ho : Odd a) (he : |a*c-b*b| = d) : Matches d u a b c := by
  have hz : ((a*c-b*b:ℤ) : ZMod d) = 0 := by
    rcases abs_choice (a*c-b*b) with h | h
    · rw [← h,he];simp
    · rw [show a*c-b*b = -(d : ℤ) by omega];simp
  push_cast at hz
  have h1 : IsUnit (a : ZMod d) := ha ▸ hu.neg
  obtain ⟨w, hw⟩ := (show (a : ZMod d) ∣ (b : ZMod d) from h1.dvd)
  refine ⟨he,.inl ho,1,w,by simp [ha],by rw [← ha,mul_one,hw],?_⟩
  rw [← ha]
  apply h1.mul_right_injective
  dsimp only
  rw [sub_eq_zero.mp hz]
  conv_lhs => rw [hw]
  ring

end BinaryForm
end ConnectedDS
