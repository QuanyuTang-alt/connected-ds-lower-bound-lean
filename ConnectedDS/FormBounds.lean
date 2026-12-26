module

public import ConnectedDS.BinaryForm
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
variable {d : ℕ} {u a b c : ℤ}

theorem diagonal_small (hm : Matches d u a b c) (ha : a ≠ 0) (hb : 2*|b| ≤ |a|)
    (hc : |a| ≤ |c|) : |c| ≤ 2*d := by
  have h1 : |a| * |c| ≤ (d : ℤ) + |b| * |b| := by
    rw [← abs_mul,← abs_mul,← hm.discr]
    simpa only [sub_add_cancel] using abs_add_le (a*c-b*b) (b*b)
  have h2 := mul_le_mul hb (hb.trans hc) (by positivity) (abs_nonneg a)
  have h3 : 1 ≤ |a| := Int.add_one_le_iff.mpr (abs_pos.mpr ha)
  nlinarith only [h1,h2,mul_le_mul_of_nonneg_right h3 (abs_nonneg c),mul_self_nonneg |b|]

theorem reduce {u : ℤ} (hs : ∃ a b c, Matches d u a b c) (hd : 0 < d) :
    ∃ a b c, Matches d u a b c ∧ |a| ≤ 2*d ∧ |b| ≤ 2*d ∧ |c| ≤ 2*d := by
  let P (m : ℕ) := ∃ a b c, Matches d u a b c ∧ a.natAbs = m
  have he : ∃ m, P m := by
    obtain ⟨a,b,c,h⟩ := hs
    exact ⟨_,a,b,c,h,rfl⟩
  obtain ⟨a,b,c,h,hm⟩ := Nat.find_spec he
  by_cases ha : a = 0
  · subst a
    have hb : b*b = d := by simpa [abs_of_nonneg (mul_self_nonneg b)] using h.discr
    have hn : b ≠ 0 := by intro hh;rw [hh,zero_mul] at hb;omega
    obtain ⟨k,hk⟩ := nearest (2*b) c (by omega)
    have h1 : |b| ≤ d := by
      have h2 : 1 ≤ |b| := Int.add_one_le_iff.mpr (abs_pos.mpr hn)
      have h3 : |b| * |b| = d := by rw [← abs_mul,hb,abs_of_nonneg (by omega)]
      nlinarith [h3]
    rw [abs_mul (2:ℤ) b,abs_of_pos (by decide : (0:ℤ) < 2)] at hk
    have hs' := h.shear k
    simp only [zero_mul,add_zero] at hs'
    exact ⟨_,_,_,hs',by simp,by omega,by omega⟩
  obtain ⟨k,hk⟩ := nearest a b ha
  have hs' := h.shear k
  have hc : |a| ≤ |c+2*b*k+a*k*k| := by
    have ht := Nat.find_min' he (show P (c+2*b*k+a*k*k).natAbs from
      ⟨_,_,_,hs'.swap,rfl⟩)
    rw [← hm] at ht
    simpa using (Int.ofNat_le.mpr ht)
  have ht := diagonal_small hs' ha hk hc
  exact ⟨_,_,_,hs',by omega,by omega,ht⟩

end BinaryForm
end ConnectedDS
