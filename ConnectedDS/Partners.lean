module

public import ConnectedDS.ExactSizes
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

variable {P ρ n : ℝ} {o : I} {w : H → I} {p : H → ℕ} {D : Frame (plug s B A) I}

variable {T R g η t : ℝ} {α : H → ℝ} {f : H → U} {l : H}

variable {a b : ℝ}

/-- Every position has one close partner at the same port. -/
structure Paired (p : H → ℕ) (f : H → U) (a b : ℝ) : Prop where
  pos : 2 ≤ a
  remote : 4 ≤ b
  twin : ∀ l, ∃ i, i ≠ l ∧ f l = f i ∧ |(p l:ℝ)-p i| ≤ a ∧
    ∀ j, j ≠ l → j ≠ i → f l = f j → 2*b ≤ |(p l:ℝ)-p j|

theorem Paired.large (d : Paired p f a b) (ht : b ≤ t) (h1 : |t-p l| ≤ 2)
    (h2 : ∀ i, i ≠ l → t ≠ p i) :
    1/(2*a) ≤ |rest p f l t (f l)| + (Fintype.card H:ℝ)*(2/b) + 1/t := by
  obtain ⟨i,hi,hf,hp,hh⟩ := d.twin l
  let F := fun j => if f l = f j then weight t (p j) else 0
  let S := (univ.erase l).erase i
  have hb : 0 < b := by linarith [d.remote]
  have hm (j : H) (hj : j ∈ S) : |F j| ≤ 2/b := by
    obtain ⟨hj1,hj⟩ := mem_erase.mp hj
    have hj2 := (mem_erase.mp hj).1
    unfold F
    split_ifs with he
    · apply weight_abs hb ht
      have h3 := abs_le.mp h1
      rcases le_abs.mp (hh j hj2 hj1 he) with hw|hw
      · exact le_abs.mpr (Or.inl (by linarith [d.remote]))
      · exact le_abs.mpr (Or.inr (by linarith [d.remote]))
    rw [abs_zero]
    positivity
  have hs : |∑ j ∈ S, F j| ≤ (Fintype.card H:ℝ)*(2/b) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum hm).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ S) (by positivity)
  have he : rest p f l t (f l) = weight t (p i) + ∑ j ∈ S, F j := by
    have hi' : i ∈ univ.erase l := mem_erase.mpr ⟨hi,mem_univ _⟩
    have hw := add_sum_erase _ F hi'
    rw [show F i = weight t (p i) by simp [F,hf]] at hw
    exact hw.symm
  have hw : |t-p i| ≤ 2*a := by
    have hy := abs_le.mp h1
    have hx := abs_le.mp hp
    rw [abs_le];constructor <;> linarith [d.pos]
  have hu := one_div_le_one_div_of_le (abs_pos.mpr (sub_ne_zero.mpr (h2 i hi))) hw
  have hl : |1/(t-p i)| ≤ |weight t (p i)| + 1/t := by
    have hv := abs_add_le (weight t (p i)) (1/t)
    rw [abs_of_pos (one_div_pos.mpr (hb.trans_le ht))] at hv
    simpa only [weight,sub_add_cancel] using hv
  have hz := abs_sub (rest p f l t (f l)) (∑ j ∈ S, F j)
  rw [he,add_sub_cancel_right] at hz
  rw [abs_div,abs_one] at hl
  rw [he]
  linarith

theorem noninteger (q : Paired p f a b) (c : Precision p n T P R g ρ η)
    (u : Samples p α n T P ρ) (hb : 2*b ≤ P)
    (hd : 4*(10*n/P^2) + Fintype.card H*(2/b) + 4/P < 1/(2*a))
    (r : Residual B n T) (he : ∀ i, EigenAt (join p B f) (α i)) (i : H) (j : ℕ) :
    α i ≠ j := by
  intro hv
  have hx : α i = (p i:ℝ)+1 := by
    have hh := abs_le.mp (u.fine i)
    rw [hv] at hh ⊢
    have h1 : (j:ℝ) > p i := by linarith [c.tiny]
    have h2 : (j:ℝ) < p i + (2:ℝ) := by linarith [c.tiny]
    have h3 : j > p i := by exact_mod_cast h1
    have h4 : j < p i + 2 := by exact_mod_cast h2
    exact_mod_cast (show j = p i + 1 by omega)
  have hl := q.large (show b ≤ α i by linarith [(u.mid i).low]) (u.two c i) (u.slot c i).apart
  have hs := u.estimates c r he i
  rw [weight,show α i - p i = 1 by linarith,div_one] at hs
  have ht := one_div_le_one_div_of_le (show 0 < P/2 by linarith [c.big]) (u.mid i).low
  rw [show 1/(P/2) = 2/P by ring] at ht
  have hu : |rest p f i (α i) (f i)| ≤ 4*(10*n/P^2)+1/(α i) := by
    have h1 := abs_le.mp hs
    rw [abs_le]
    constructor <;> linarith [one_div_pos.mpr (u.mid i).tpos]
  linarith [show 4/P = 2*(2/P) by ring]

end Reader
end ConnectedDS
