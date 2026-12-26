module

public import ConnectedDS.PathJets
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Reader

namespace Arms

set_option linter.unusedSectionVars false

open Border

variable {V W U K : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K]

variable {A B : Matrix V V ℤ} {Z Y : Matrix V K ℤ}

variable {x y : V → ℤ} {i j : V}

@[expose] def point (i : V) : V → ℤ := Pi.single i 1

@[simp] theorem left (x : V → ℤ) (i : V) : point i ⬝ᵥ x = x i := by simp [point]
@[simp] theorem right (x : V → ℤ) (i : V) : x ⬝ᵥ point i = x i := by simp [point]
@[simp] theorem here (i : V) : point i i = 1 := Pi.single_eq_same ..
@[simp] theorem there (h : i ≠ j) : point i j = 0 := Pi.single_eq_of_ne h.symm _

theorem point_ge (i j : V) : 0 ≤ point i j := by
  by_cases h : i=j
  · subst i; simp
  simp [there h]

theorem nz_unit (h : x ⬝ᵥ x = 1) (hx : ∀ i, 0 ≤ x i) : ∃ i, x = point i := by
  obtain ⟨i,a,ha,he⟩ := signed_unit h
  have h1 : 0 ≤ a := by simpa [he] using hx i
  rw [abs_of_nonneg h1] at ha
  exact ⟨i,by rw [he,ha];funext k;simp [point,Pi.single_apply]⟩

theorem two (h : x ⬝ᵥ x = 2) (hx : ∀ i, 0 ≤ x i) :
    ∃ i j, i ≠ j ∧ x = point i + point j := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! hh
    rw [show x = 0 from funext hh,zero_dotProduct] at h
    norm_num at h
  have hu : x i * x i ≤ 2 := by
    rw [← h]
    exact single_le_sum (f := fun j => x j * x j) (fun _ _ => mul_self_nonneg _) (mem_univ i)
  have he : x i = 1 := by
    by_contra hn
    have hy : 2 ≤ x i := by have := hx i;omega
    nlinarith
  have hj : (x-point i) ⬝ᵥ (x-point i) = 1 := by
    rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,h,left,left,right,here,he]
    norm_num
  have hy (j : V) : 0 ≤ (x-point i) j := by
    rw [Pi.sub_apply]
    by_cases hh : i=j
    · subst j; simp [he]
    simpa [there hh] using hx j
  obtain ⟨j,hj⟩ := nz_unit hj hy
  refine ⟨i,j,?_,by rw [← hj,add_sub_cancel]⟩
  rintro rfl
  have := congrFun hj i
  simp [he] at this

theorem nonneg_dot (h : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (he : x ⬝ᵥ y = 0) (hi : x i = 1) : y i = 0 := by
  have hu := (Finset.sum_eq_zero_iff_of_nonneg (s := univ)
    (f := fun j => x j * y j) (fun j _ => mul_nonneg (h j) (hy j))).mp he i (mem_univ _)
  simpa [hi] using hu

theorem bit_ge {a : ℤ} (h : Bit a) : 0 ≤ a := by rcases h with h|h <;> simp [h]

theorem binary_ge {M : Matrix V W ℤ} (h : ConnectedDS.Binary M) (i j) : 0 ≤ M i j :=
  bit_ge (h i j)

theorem image_ge (h : Adjacency A) (hx : ∀ i, 0 ≤ x i) (i : V) : 0 ≤ (A *ᵥ x) i :=
  sum_nonneg (fun j _ => mul_nonneg (binary_ge h.bits i j) (hx _))

theorem coord_point (A : Matrix V V ℤ) (i j : V) :
    (A *ᵥ point i) j = A j i := by rw [point,mulVec_single_one];rfl

end Arms

end Reader
end ConnectedDS
