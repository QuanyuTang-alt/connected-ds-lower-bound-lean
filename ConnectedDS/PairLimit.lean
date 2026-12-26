module

public import ConnectedDS.EntropyBudget
public import ConnectedDS.Clusters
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

variable {P ε δ Z x : ℝ} {k : ℕ}

variable {F : Matrix V J ℝ} {M : Matrix V V ℝ} {s b : Finset V}

theorem gram_upper (h : Fᵀ * F = 1) (i : V) : gram F i i ≤ 1 := by
  have hf := gram_psd F
  have he : gram F * gram F = gram F := by
    rw [gram,← Matrix.mul_assoc,Matrix.mul_assoc F Fᵀ,h,Matrix.mul_one]

  let f := fun j => gram F i j * gram F j i
  have hn (j : V) : 0 ≤ f j := by
    have hj : gram F j i = gram F i j := by simpa using hf.1.apply i j
    simp only [f,hj];exact mul_self_nonneg _
  have hl : f i ≤ ∑ j, f j := single_le_sum (fun j _ => hn j) (mem_univ _)
  change _ ≤ (gram F * gram F) i i at hl
  rw [he] at hl
  dsimp only [f] at hl
  nlinarith

theorem large_pair {a y z w : ℝ} (ha : 0 < a) (_hy : 0 ≤ y) (hy' : y ≤ a)
    (hz : 0 ≤ z) (hz' : z ≤ a) (hw : a ≤ 3*w) :
    y*z-w*w ≤ 8/9 * a^2 := by
  nlinarith [mul_le_mul hy' hz' hz ha.le]

theorem Sole.pair (u : Sole F Z s b) (t : Tolerance P ε δ Z k)
    (hZ : 0 < Z) (hc : s.card = k) (hx : ∀ i ∈ s, P * gram F i i ≤ 1+δ)
    {i j : V} (hi : i ∈ s) (hj : j ∈ s) (hn : i ≠ j) :
    P * gram F i j < 1/2 := by
  let a := (1+δ)/P
  have hp : 0 < P := by linarith [t.large]
  have ha : 0 < a := div_pos (by linarith [t.delta]) hp
  have hl (v : V) (hv : v ∈ s) : gram F v v ≤ a :=
    (le_div_iff₀ hp).mpr (by rw [mul_comm];exact hx v hv)
  by_contra! he
  have hw : a ≤ 3 * gram F i j := (div_le_iff₀ hp).mpr (by linarith [t.tiny])
  let r : Finset V := {i,j}
  let v := s \ r
  have hsub : r ⊆ s := insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩
  have he' : v ∪ r = s := sdiff_union_of_subset hsub
  have hd : Disjoint v r := sdiff_disjoint
  have hk : v.card + 2 = k := by
    have h := card_union_of_disjoint hd
    rw [he',hc] at h
    simpa [r,hn] using h.symm
  have hr : minor (gram F) r ≤ 8/9 * a^2 := by
    have hs : gram F j i = gram F i j := by simpa using (gram_psd F).1.apply i j
    rw [show r = {i,j} from rfl,minor_pair _ hn,hs]
    exact large_pair ha (gram_psd F).diag_nonneg (hl i hi) (gram_psd F).diag_nonneg (hl j hj) hw
  have hc' : ∏ l ∈ v, gram F l l ≤ a^v.card := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => (gram_psd F).diag_nonneg)
      (fun _ hh => hl _ (mem_sdiff.mp hh).1)
  have hq := (minor_mul_bound (gram_psd F) v r hd).trans
    (mul_le_mul hc' hr (minor_ge (gram_psd F) r) (pow_nonneg ha.le _))
  rw [he',show a^v.card * (8/9 * a^2) = 8/9 * a^k by rw [← hk,pow_add];ring] at hq
  have hh := mul_le_mul_of_nonneg_left hq hZ.le
  rw [u.exact_mass] at hh
  have hu : Z*a^k ≤ 101/100 := t.narrow
  linarith

end Reader
end ConnectedDS
