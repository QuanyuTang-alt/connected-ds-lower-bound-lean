module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import ConnectedDS.Rare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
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

abbrev Step (q : ℕ) := Bool × Fin (q+1)
@[expose] def val {q : ℕ} (s : Step q) : ℝ :=
  if s.1 then (s.2.val:ℝ)/q else -(s.2.val:ℝ)/q

theorem truncate {x : ℝ} {q : ℕ} (hx : |x| ≤ 1) (hq : 0 < q) :
    ∃ s : Step q, |val s| ≤ |x| ∧ |x - val s| ≤ 1/(q:ℝ) := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast hq
  have h1 := Nat.floor_le (show 0 ≤ |x| * (q:ℝ) by positivity)
  have h2 := Nat.lt_floor_add_one (|x| * (q:ℝ))
  have h3 := h1.trans (mul_le_of_le_one_left hp.le hx)
  let j : Fin (q+1) := ⟨⌊|x| * q⌋₊,Nat.lt_succ_of_le (by exact_mod_cast h3)⟩
  have h4 : (j.val:ℝ)/q ≤ |x| := (div_le_iff₀ hp).mpr h1
  have h5 : |x| - (j.val:ℝ)/q ≤ 1/q := by
    rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hp,add_comm]
    exact h2.le
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h] at h4 h5
    refine ⟨(true,j),?_⟩
    simp only [val,ite_true,abs_of_nonneg (by positivity : 0 ≤ (j.val:ℝ)/q),
      abs_of_nonneg (sub_nonneg.mpr h4),abs_of_nonneg h]
    exact ⟨h4,h5⟩
  · rw [abs_of_neg (not_le.mp h)] at h4 h5
    refine ⟨(false,j),?_⟩
    simp only [val,Bool.false_eq_true,ite_false,neg_div,abs_neg,abs_of_neg (not_le.mp h),
      abs_of_nonneg (by positivity : 0 ≤ (j.val:ℝ)/q)]
    exact ⟨h4,abs_le.mpr ⟨by linarith,by linarith [show (0:ℝ) ≤ 1/q by positivity]⟩⟩

omit [DecidableEq I] in
theorem coord {x : I → ℝ} (hx : x ⬝ᵥ x ≤ 1) (i : I) : |x i| ≤ 1 := by
  have he : x i * x i ≤ 1 :=
    (single_le_sum (f := fun j => x j*x j) (fun _ _ => mul_self_nonneg _) (mem_univ i)).trans hx
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

omit [DecidableEq I] in
theorem mesh {x : I → ℝ} {q : ℕ} (hx : x ⬝ᵥ x ≤ 1) (hq : 0 < q) :
    ∃ s : I → Step q, (val ∘ s) ⬝ᵥ (val ∘ s) ≤ 1 ∧ ∀ i, |x i - val (s i)| ≤ 1/(q:ℝ) := by
  choose s hs ht using fun i => truncate (coord hx i) hq
  refine ⟨s,le_trans ?_ hx,ht⟩
  apply sum_le_sum
  intro i _
  simpa only [sq,Function.comp_apply] using sq_le_sq.mpr (hs i)

theorem mesh_size (I : Type) [Fintype I] [DecidableEq I] (L : ℕ) :
    (univ : Finset (I → Step (2^(2*L)))).card ≤ 2^((2*L+2)*Fintype.card I) := by
  rw [card_univ,Fintype.card_fun,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,pow_mul _ (2*L+2)]
  apply Nat.pow_le_pow_left
  rw [pow_add]
  have := Nat.one_le_two_pow (n := 2*L)
  omega

end Concentration
end ConnectedDS
