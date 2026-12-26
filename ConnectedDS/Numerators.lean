module

public import ConnectedDS.WordProduct
public import ConnectedDS.BitBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Real
open scoped Classical
noncomputable section
namespace ConnectedDS

theorem gram_entry_bound {I J : Type} [Fintype I] [DecidableEq J]
    {A : Matrix I J ℤ} {h : ℤ} (ha : Aᵀ * A = h • (1 : Matrix J J ℤ)) (i : I) (j : J) :
    |A i j| ≤ h := by
  have he := congrArg (fun M : Matrix J J ℤ => M j j) ha
  change (Aᵀ * A) j j = h * (1 : Matrix J J ℤ) j j at he
  simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply_eq, mul_one] at he
  have hu : A i j * A i j ≤ h := by
    rw [← he]
    exact single_le_sum (f := fun k => A k j * A k j)
      (fun _ _ => mul_self_nonneg _) (mem_univ i)
  rw [abs_le]
  constructor <;> nlinarith

namespace QuaternionWord
variable {N j d B : ℕ}

/-- The distinct possible endpoint entries, together with an explicit
choice of a generating list for each value. -/
structure Retained (j d B : ℕ) where
  coord : Index
  values : Finset ℤ
  word : ↥values → Word (2^j) d B
  realizes : ∀ z : ↥values, product (word z) coord 0 = z.val
  many : Fintype.card (Word (2^j) d B) ≤ values.card ^ 4

theorem retained_exists (j d B : ℕ) : Nonempty (Retained j d B) := by
  obtain ⟨i,hi⟩ := coordinate_range (product_injective (j := j) (d := d) (B := B))
  let T := univ.image (fun x : Word (2^j) d B => product x i 0)
  have ht (z : ↥T) : ∃ u : Word (2^j) d B, product u i 0 = z.val := by
    obtain ⟨u,_,he⟩ := mem_image.mp z.property
    exact ⟨u,he⟩
  refine ⟨i,T,fun z => (ht z).choose,fun z => (ht z).choose_spec,?_⟩
  simpa only [Index,Fintype.card_fin] using hi

namespace Retained
variable (D : Retained j d B)

theorem number (hw : 1 ≤ window N)
    (h : window N^100 ≤ (Fintype.card (Word (2^j) d B) : ℝ)) :
    window N ^ 24 ≤ (Fintype.card (↥D.values) : ℝ) := by
  rw [Fintype.card_coe]
  have hu := (Nat.cast_le (α := ℝ) |>.mpr D.many)
  rw [Nat.cast_pow] at hu
  have he : (window N^24)^4 ≤ (D.values.card : ℝ)^4 := by
    rw [← pow_mul]
    exact le_trans (pow_le_pow_right₀ hw (by decide : 24*4 ≤ 100)) (h.trans hu)
  exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (Nat.cast_nonneg _) he

theorem bit_height (hn : 1 ≤ N) (hl : 5^j ≤ N) (hs : B*(d*2^j) ≤ N) :
    ∃ Z, BitBound N 12 Z ∧ ∀ z : ↥D.values, |(z.val : ℝ)| ≤ Z := by
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have ht : BitBound N 1 ((5 : ℝ)^j) := BitBound.of_le (one_le_pow₀ (by norm_num))
    (by rw [pow_one]; exact_mod_cast hl)
  have hs' : ((B*(d*2^j) : ℕ) : ℝ) ≤ (N : ℝ)^1 := by rw [pow_one]; exact_mod_cast hs
  refine ⟨_,(ht.pow hs').mono hn1 (by decide),fun z => ?_⟩
  have hh := gram_entry_bound (product_gram (D.word z)) D.coord 0
  rw [D.realizes z, Nat.mul_comm _ j, pow_mul] at hh
  exact_mod_cast hh

end Retained
end QuaternionWord
end ConnectedDS
