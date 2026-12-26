module

public import ConnectedDS.Waves
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Real
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Reader

set_option linter.unusedSectionVars false

variable {V J I : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  [Fintype I] [DecidableEq I]

variable {M : Matrix V V ℝ}

variable {U H : Type} [Fintype U] [DecidableEq U] [Fintype H] [DecidableEq H]
    {s : H → ℕ} {B : Matrix U U ℝ} {A : Matrix U H ℝ}

variable {K : Type} [Fintype K] [DecidableEq K] {v : K → U} {t : ℝ} {f : H → K}
    {E : Matrix K K ℝ} {l : H}

variable {i : K} {z W : K → ℝ} {η e : ℝ}

namespace Wave
variable {b : ℕ} (q : Wave E W i t b z) (h : Weak W E η e)
include q h

theorem safe (ht : 0 < t) : t ≠ b := by
  intro he
  have hs := q.core
  have hl := q.action h i
  rw [← he,sub_self,zero_mul,zero_mul] at hs
  exact (mul_pos ht (show 0 < 1+(E *ᵥ z) i by linarith [(abs_le.mp hl).1,h.tiny])).ne hs

theorem balance (ht : 0 < t) :
    (weight t b + W i) * (1+(E *ᵥ z) i) = 1 := by
  have hh := sub_ne_zero.mpr (q.safe h ht)
  rw [weight]
  field_simp
  linarith [q.core]

theorem weight_bound (ht : 0 < t) : |weight t b + W i - 1| ≤ 4*e := by
  have ha := q.action h i
  have he : (weight t b + W i - 1)*(1 + (E *ᵥ z) i) = -(E *ᵥ z) i := by
    linarith [q.balance h ht]
  have hu := congrArg abs he
  rw [abs_mul,abs_neg] at hu
  have hl : 1/2 ≤ |1 + (E *ᵥ z) i| := by
    linarith [le_abs_self (1 + (E *ᵥ z) i),(abs_le.mp ha).1,h.tiny]
  linarith [mul_le_mul_of_nonneg_left hl (abs_nonneg (weight t b + W i - 1))]

end Wave

structure Slot (s : H → ℕ) (l : H) (t η : ℝ) : Prop where
  apart : ∀ j, j ≠ l → t ≠ s j
  cost : ∑ j ∈ univ.erase l, |weight t (s j)| ≤ η
  tiny : η ≤ 1/100

theorem Slot.weak (h : Slot s l t η) (f : H → K) (he : NormBound E e) (hp : 0 ≤ e)
    (ht : e ≤ 1/100) : Weak (rest s f l t) E η e :=
  ⟨(rest_abs s f l t).trans h.cost,he,hp,ht,h.tiny⟩

theorem weight_abs {g : ℝ} (hg : 0 < g) (ht : g ≤ t) {b : ℕ}
    (hd : g ≤ |t-b|) : |weight t b| ≤ 2/g := by
  apply (abs_sub _ _).trans
  rw [abs_div,abs_div,abs_one,abs_of_pos (hg.trans_le ht)]
  linarith [one_div_le_one_div_of_le hg ht,one_div_le_one_div_of_le hg hd,
    show 2/g = 1/g+1/g by ring]

theorem slot_of_space {g : ℝ} (hg : 0 < g) (ht : g ≤ t)
    (hd : ∀ i, i ≠ l → g ≤ |t-s i|) (hh : (Fintype.card H:ℝ)*(2/g) ≤ η)
    (he : η ≤ 1/100) : Slot s l t η := by
  refine ⟨fun i hi => sub_ne_zero.mp (abs_pos.mp (hg.trans_le (hd i hi))),?_,he⟩
  have hl := sum_le_sum (s := univ.erase l) (fun i hi =>
    weight_abs hg ht (hd i (mem_erase.mp hi).1))
  rw [sum_const,nsmul_eq_mul] at hl
  apply hl.trans
  apply le_trans _ hh
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ (univ.erase l)) (by positivity)

variable {n T P : ℝ}

theorem slot_wave (r : Residual B n T) (h : Middle n T P t)
    (he : EigenAt (join s B (v ∘ f)) t)
    (hv : Function.Injective v) (hs : Slot s l t η)
    (hh : 10*n/P^2 ≤ 1/100) :
    ∃ z, Wave ((r.E.err t).submatrix v v) (rest s f l t) (f l) t (s l) z := by
  obtain ⟨y,z,q⟩ := transmission r h hv he
  have hw : NormBound ((r.E.err t).submatrix v v) (10*n/P^2) := fun _ _ => r.rough h _ _
  exact q.wave h.tpos hs.apart (hs.weak f hw (by have := h.npos;positivity) hh)

end Reader
end ConnectedDS
