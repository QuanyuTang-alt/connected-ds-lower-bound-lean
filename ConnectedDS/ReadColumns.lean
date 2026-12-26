module

public import ConnectedDS.Transport
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Cells

variable {V W K : Type} [Fintype V] [Fintype W]
namespace Mirror

@[expose] def Carries (u : Mirror V W) (A : Matrix V V ℝ) (B : Matrix W W ℝ) (x : V → ℝ) :=
  u.apply (A *ᵥ x) = B *ᵥ u.apply x

@[expose] def Reads (u : Mirror V W) (x : V → ℝ) :=
  (∀ i, Binary (x i)) ∧ ∀ j, Binary (u.apply x j)

variable {u : Mirror V W} {A : Matrix V V ℝ} {B : Matrix W W ℝ} {x y z : V → ℝ}
theorem Carries.add (h : u.Carries A B x) (g : u.Carries A B y) :
    u.Carries A B (x+y) := by unfold Carries at *;rw [mulVec_add,map_add,h,g,map_add,mulVec_add]
theorem Carries.sub (h : u.Carries A B x) (g : u.Carries A B y) :
    u.Carries A B (x-y) := by unfold Carries at *;rw [mulVec_sub,map_sub,h,g,map_sub,mulVec_sub]
theorem Carries.smul (c : ℝ) (h : u.Carries A B x) :
    u.Carries A B (c • x) := by unfold Carries at *;rw [mulVec_smul,map_smul,h,map_smul,mulVec_smul]
theorem Carries.sum [Fintype K] {x : K → V → ℝ} (h : ∀ k, u.Carries A B (x k)) :
    u.Carries A B (∑ k, x k) := by
  unfold Carries at *
  rw [mulVec_sum,map_sum,map_sum,mulVec_sum]
  exact sum_congr rfl (fun k _ => h k)

theorem Reads.subset (hx : u.Reads x) (hy : u.Reads y) (h : ∀ i, x i = 1 → y i = 1)
    (j : W) (hj : u.apply x j = 1) : u.apply y j = 1 := by
  have he : u.apply x ⬝ᵥ (u.apply x - u.apply y) = 0 := by
    rw [dotProduct_sub,u.dot,u.dot,← dotProduct_sub,dotProduct]
    apply sum_eq_zero
    intro i _
    rcases hx.1 i with e|e
    · rw [e,zero_mul]
    · simp [e,h i e]
  have hn : ∀ i ∈ univ, 0 ≤ u.apply x i * (u.apply x - u.apply y) i := by
    intro i _
    rcases hx.2 i with a|a <;> rcases hy.2 i with b|b <;> norm_num [a,b]
  have hp := (sum_eq_zero_iff_of_nonneg hn).mp he j (mem_univ _)
  simp only [Pi.sub_apply,hj,one_mul,sub_eq_zero] at hp
  exact hp.symm

theorem Reads.inter (hx : u.Reads x) (hy : u.Reads y) (hz : u.Reads (x*y)) :
    u.apply (x*y) = u.apply x * u.apply y := by
  have h1 := hz.subset hx (by intro i;rcases hx.1 i with e|e <;> simp [e])
  have h2 := hz.subset hy (by intro i;rcases hy.1 i with e|e <;> simp [e])
  have he : u.apply x ⬝ᵥ u.apply y = u.apply (x*y) ⬝ᵥ u.apply (x*y) := by
    rw [u.dot,u.dot,dotProduct,dotProduct]
    apply sum_congr rfl
    intro i _
    rcases hx.1 i with a|a <;> rcases hy.1 i with b|b <;> simp [a,b]
  have hn : ∀ j ∈ univ, 0 ≤ u.apply x j * u.apply y j - u.apply (x*y) j * u.apply (x*y) j := by
    intro j _
    rcases hz.2 j with e|e
    · simpa only [e,zero_mul,sub_zero] using mul_nonneg (hx.2 j).bounds.1 (hy.2 j).bounds.1
    · simp [e,h1 j e,h2 j e]
  funext j
  have hp := (sum_eq_zero_iff_of_nonneg hn).mp (by rw [sum_sub_distrib]; exact sub_eq_zero.mpr he)
    j (mem_univ j)
  rw [Pi.mul_apply,sub_eq_zero.mp hp]
  rcases hz.2 j with e|e <;> simp [e]

theorem Reads.size (h : u.Reads x) : ∑ j, u.apply x j = ∑ i, x i := by
  have hb : ∀ {I : Type} [Fintype I] (f : I → ℝ), (∀ i, Binary (f i)) →
      ∑ i, f i = f ⬝ᵥ f := by
    intro I _ f hf
    apply sum_congr rfl
    intro i _
    rcases hf i with e|e <;> simp [e]
  rw [hb _ h.2,u.dot,← hb _ h.1]

end Mirror

namespace Transport
variable {P : Marked V K} {Q : Marked W K}

theorem carries (t : Transport P Q) (i : K) :
    t.val.Carries P.adj Q.adj (P.cols.col i) := by
  rw [Mirror.Carries,t.property,t.next]

theorem reads (t : Transport P Q) (i : K) : t.val.Reads (P.cols.col i) :=
  ⟨col_binary _ _,by rw [t.property];exact col_binary _ _⟩
end Transport

end Cells
end ConnectedDS
