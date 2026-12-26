module

public import ConnectedDS.WeakFeed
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

theorem rest_abs (s : H → ℕ) (f : H → K) (l : H) (t : ℝ) :
    ∑ j, |rest s f l t j| ≤ ∑ i ∈ univ.erase l, |weight t (s i)| := by
  unfold rest
  apply le_trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [sum_eq_single_of_mem (f i) (mem_univ _)]
  · simp
  intro j _ hj
  simp [hj]

structure Wave (E : Matrix K K ℝ) (W : K → ℝ) (i : K)
    (t : ℝ) (a : ℕ) (z : K → ℝ) : Prop extends Feed E W i z where
  normalized : z i = 1
  core : (t-a)*t*(1-W i*(1+(E *ᵥ z) i)) = a * (1+(E *ᵥ z) i)

theorem Signal.wave {y : H → ℝ} (q : Signal s f t E y z) (ht : 0 < t)
    (hs : ∀ j, j ≠ l → t ≠ s j) (h : Weak (rest s f l t) E η e) :
    ∃ v, Wave E (rest s f l t) (f l) t (s l) v := by
  have hf : Feed E (rest s f l t) (f l) z := by
    constructor
    intro j hj
    simpa only [hj,↓reduceIte,zero_add] using q.split ht hs j
  have hg := q.split ht hs (f l)
  simp only [↓reduceIte] at hg
  have hz : z (f l) ≠ 0 := by
    intro hn
    have hx := hf.tail h
    rw [hn,abs_zero,mul_zero] at hx
    have hw : z = 0 := by
      funext j
      by_cases he : j = f l
      · rw [he];exact hn
      exact abs_nonpos_iff.mp ((coord_tail z he).trans hx)
    rw [hw,mulVec_zero] at hg
    apply q.nz
    funext j
    by_cases he : j = l
    · subst j
      simp at hg
      exact hg.symm
    rw [q.other ht hs he,hw,mulVec_zero,Pi.zero_apply,Pi.zero_apply,add_zero,mul_zero]
  let a := (z (f l))⁻¹
  have he : a*z (f l) = 1 := inv_mul_cancel₀ hz
  refine ⟨a • z,⟨?_⟩,he,?_⟩
  · intro j hj
    simp only [mulVec_smul,Pi.smul_apply,smul_eq_mul]
    linarith [congrArg (a * ·) (hf.off j hj)]
  rw [mulVec_smul,Pi.smul_apply,smul_eq_mul]
  have hy : 1 - rest s f l t (f l)*(1 + a*(E *ᵥ z) (f l)) = a*y l := by
    have hu := congrArg (a * ·) hg
    rw [he] at hu
    linarith [congrArg (rest s f l t (f l) * ·) he]
  rw [hy]
  linarith [congrArg (a * ·) (q.eq l),congrArg ((s l:ℝ) * ·) he]

namespace Wave
variable {b : ℕ} (q : Wave E W i t b z) (h : Weak W E η e)
include q h

theorem size : tailSize i z ≤ 2*η*e := by
  simpa [q.normalized] using q.toFeed.tail h

theorem action (j : K) : |(E *ᵥ z) j| ≤ 2*e := by
  have hs : 2*η*e ≤ 1 := by nlinarith [h.sparse,h.tiny,h.pos]
  have hh := h.entries.action z i j
  rw [q.normalized,abs_one] at hh
  linarith [mul_le_mul_of_nonneg_left ((q.size h).trans hs) h.pos]

theorem near (ht : 100 ≤ t) : |t-((b:ℝ)+1)| ≤ 10*(η + e + 1/t) := by
  let a := (E *ᵥ z) i
  have ha : |a| ≤ 2*e := q.action h i
  have hb : |1+a| ≤ 2 := (abs_add_le 1 a).trans (by rw [abs_one];linarith [h.tiny])
  have ht' : 0 < t := by linarith
  have h1 : |W i * (1+a)| ≤ 2*η := by
    rw [abs_mul,mul_comm]
    exact mul_le_mul hb (h.at_coord i) (abs_nonneg _) (by norm_num)
  have h2 : |(1+a)/t| ≤ 2*(1/t) := by
    rw [abs_div,abs_of_pos ht',← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right hb ht'.le
  let L := 1 - W i * (1+a) + (1+a)/t
  have h3 : 1/t ≤ 1/100 := one_div_le_one_div_of_le (by norm_num) ht
  have h4 : 1/2 ≤ L := by
    unfold L
    linarith [h.sparse,(abs_le.mp h1).2,(abs_le.mp h2).1]
  have hd : (t-b)*L = 1+a := by
    have he := q.core
    change (t-b)*t*(1-W i*(1+a)) = b * (1+a) at he
    unfold L
    field_simp
    linarith
  have hh : |(t-((b:ℝ)+1))*L| ≤ 2*e + 2*η + 2*(1/t) := by
    rw [show (t-((b:ℝ)+1))*L = 1+a-L by linarith]
    unfold L
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp h1).1,
      (abs_le.mp h1).2,(abs_le.mp h2).1,(abs_le.mp h2).2]
  rw [abs_mul,abs_of_pos (by linarith : 0 < L)] at hh
  linarith [mul_le_mul_of_nonneg_left h4 (abs_nonneg (t-((b:ℝ)+1))),h.pos,h.nonneg,
    show 0 ≤ 1/t by positivity]

end Wave

end Reader
end ConnectedDS
