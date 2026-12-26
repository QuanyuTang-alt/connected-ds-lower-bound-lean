module

public import ConnectedDS.FormBounds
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

theorem Matches.odd_second (h : Matches d u a b c) (hd : Odd d) (ha : Odd a) (hb : Even b) :
    Odd c := by
  have h1 : Odd (a*c-b*b) := by
    have hh : Odd |a*c-b*b| := by rw [h.discr]; exact_mod_cast hd
    rcases abs_choice (a*c-b*b) with he | he <;> rw [he] at hh
    · exact hh
    · simpa only [neg_neg] using hh.neg
  rw [← ZMod.intCast_eq_one_iff_odd] at h1 ⊢
  push_cast at h1
  simpa [ha.intCast_zmod_two,hb.intCast_zmod_two] using h1

theorem normalize (h : Matches d u a b c) (hd : Odd d) (ha : Odd a)
    (h₁ : |a| ≤ 2*d) (h₂ : |b| ≤ 2*d) (h₃ : |c| ≤ 2*d) :
    ∃ a b c, Matches d u a b c ∧ Odd a ∧ Even b ∧ Odd c ∧
      |a| ≤ 8*d ∧ |b| ≤ 8*d ∧ |c| ≤ 8*d := by
  by_cases hb : Even b
  · exact ⟨a,b,c,h,ha,hb,h.odd_second hd ha hb,by omega,by omega,by omega⟩
  have hh := h.shear 1
  simp only [mul_one] at hh
  have he : Even (b+a) := (Int.not_even_iff_odd.mp hb).add_odd ha
  refine ⟨_,_,_,hh,ha,he,hh.odd_second hd ha he,by omega,?_,?_⟩
  · exact (abs_add_le _ _).trans (by omega)
  · apply (abs_add_le _ _).trans
    have ht := abs_add_le c (2*b)
    rw [abs_mul,abs_of_pos (by decide : (0:ℤ) < 2)] at ht
    omega

theorem bounded (hs : ∃ a b c, Matches d u a b c) (hd : Odd d) :
    ∃ a b c, Matches d u a b c ∧ Odd a ∧ Even b ∧ Odd c ∧
      |a| ≤ 8*d ∧ |b| ≤ 8*d ∧ |c| ≤ 8*d := by
  obtain ⟨a,b,c,h,ha,hb,hc⟩ := reduce hs (by obtain ⟨k,hk⟩ := hd;omega)
  rcases h.odd with ho | ho
  · exact normalize h hd ho ha hb hc
  · exact normalize h.swap hd ho hc hb ha

end BinaryForm
end ConnectedDS
