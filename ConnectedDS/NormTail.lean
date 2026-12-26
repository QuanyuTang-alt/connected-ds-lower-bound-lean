module

public import ConnectedDS.Mesh
public import ConnectedDS.QuadraticTail
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.GCongr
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

namespace Concentration
open Chance
variable {I : Type} [Fintype I] [DecidableEq I] {n L : ℕ}

omit [Fintype I] in
theorem entry_le (G : SimpleGraph I) (i j : I) : |centered G i j| ≤ 1 := by
  simp only [centered,of_apply]
  split_ifs <;> norm_num

theorem compare_entry {a b x y z d : ℝ} (ha : |a| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1)
    (hb : |b-y| ≤ d) (hx : |x-z| ≤ d) :
    |b*(a*z) - y*(a*x)| ≤ d+d := by
  rw [show b*(a*z) - y*(a*x) = (b-y)*(a*z) - (y*a)*(x-z) by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _)
    ((mul_le_of_le_one_right (abs_nonneg _) hz).trans ha)).trans hb)
    ((mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_right
      (abs_nonneg _) ha).trans hy)).trans hx)

theorem approximate (G : SimpleGraph I) {x y : I → ℝ} (hx : x ⬝ᵥ x ≤ 1) (hy : y ⬝ᵥ y ≤ 1)
    {q : ℕ} (hq : 0 < q) (hd : Fintype.card I * Fintype.card I ≤ q)
    (he : ∀ i, |x i - y i| ≤ 1/(q:ℝ)) :
    |x ⬝ᵥ (centered G *ᵥ x) - y ⬝ᵥ (centered G *ᵥ y)| ≤ 2 := by
  simp only [dotProduct,mulVec,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (sum_le_sum (fun i _ => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (fun j _ => compare_entry (entry_le G i j) (coord hy i) (coord hx j)
      (he i) (by rw [abs_sub_comm];exact he j)))))
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,← add_div,← mul_div_assoc]
  rw [div_le_iff₀ (by positivity)]
  have h : (Fintype.card I:ℝ)*Fintype.card I ≤ q := by exact_mod_cast hd
  linarith

@[expose] def Controlled (G : SimpleGraph I) (b : ℝ) :=
  ∀ x : I → ℝ, x ⬝ᵥ x ≤ 1 → |x ⬝ᵥ (centered G *ᵥ x)| ≤ 2*b+2

theorem norm_tail {b : ℝ} (hb : 0 ≤ b) (hi : Fintype.card I ≤ 2^L)
    (hn : ((n+(2*L+2)*Fintype.card I+1:ℕ):ℝ) ≤ b^2) :
    Rare (fun G : SimpleGraph I => ¬ Controlled G b) n := by
  let q := 2^(2*L)
  have hp : 0 < q := by unfold q;positivity
  have hd : Fintype.card I * Fintype.card I ≤ q := by
    unfold q
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul hi hi
  refine rare_cover univ (mesh_size I L)
    (fun s G => (val ∘ s) ⬝ᵥ (val ∘ s) ≤ 1 ∧ 2*b ≤ |(val ∘ s) ⬝ᵥ (centered G *ᵥ (val ∘ s))|)
    ?_ ?_
  · intro G hh
    unfold Controlled at hh
    push Not at hh
    obtain ⟨x,hx,h⟩ := hh
    obtain ⟨s,hs,he⟩ := mesh hx hp
    refine ⟨s,mem_univ _,hs,?_⟩
    have h1 := (abs_sub_abs_le_abs_sub _ _).trans (approximate G hx hs hp hd he)
    linarith
  intro s _
  by_cases h : (val ∘ s) ⬝ᵥ (val ∘ s) ≤ 1
  · rw [Nat.cast_add,Nat.cast_one] at hn
    exact (centered_tail h hb hn).mono (fun _ he => he.2) le_rfl
  · exact Rare.false_of_exclusion fun _ he => h he.1

theorem Controlled.bound {b : ℝ} {G : SimpleGraph I} (h : Controlled G b) (x : I → ℝ) :
    |x ⬝ᵥ (centered G *ᵥ x)| ≤ (2*b+2)*(x ⬝ᵥ x) := by
  by_cases hx : x = 0
  · simp [hx]
  have hp : 0 < x ⬝ᵥ x := lt_of_le_of_ne
    (sum_nonneg (fun _ _ => mul_self_nonneg _)) (Ne.symm (mt dotProduct_self_eq_zero.mp hx))
  have hs : 0 < √(x ⬝ᵥ x) := sqrt_pos_of_pos hp
  have he : (√(x ⬝ᵥ x))⁻¹ * (√(x ⬝ᵥ x))⁻¹ = (x ⬝ᵥ x)⁻¹ := by
    rw [← mul_inv,← sq,sq_sqrt hp.le]
  have hh := h ((√(x ⬝ᵥ x))⁻¹ • x)
  simp only [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,← mul_assoc,he,
    inv_mul_cancel₀ hp.ne',le_refl,forall_const,abs_mul,abs_of_pos (inv_pos.mpr hp)] at hh
  exact (inv_mul_le_iff₀ hp).mp hh |>.trans_eq (mul_comm _ _)

end Concentration
end ConnectedDS
