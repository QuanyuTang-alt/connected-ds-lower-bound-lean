module

public import ConnectedDS.Trial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Chance.Trial
variable {D E : Type} [Fintype D] [Nonempty D] {r u j d : ℕ} {R C : ℝ}
  (T : Trial D E r u j d R C)

theorem run (S : Finset E) (l : ℕ) (hl : u+l ≤ r) :
    mean (T.wealth S (u+l)) ≤ 2*C + (2/R)^l*(C*R^d) := by
  have hC := T.cap
  have hR := T.base
  have hr : 0 < R := by linarith
  induction l with
  | zero =>
    rw [pow_zero,one_mul,Nat.add_zero]
    exact (mean_le (T.wealth_start S hl)).trans (le_add_of_nonneg_left (by positivity))
  | succ l ih =>
    rw [← Nat.add_assoc]
    apply (T.step S ⟨u+l,by omega⟩ (by simp)).trans
    have h2 : 2/R ≤ 1/2 := by rw [div_le_div_iff₀ hr (by norm_num)];linarith
    have h3 := mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity : 0 ≤ 2/R)
    rw [pow_succ]
    linarith only [h3,mul_le_mul_of_nonneg_right h2 (show 0 ≤ C from hC)]

theorem run_le (S : Finset E) {t : ℕ} (ht : t ≤ r) (hu : u+2*d ≤ t) :
    mean (T.wealth S t) ≤ 3*C := by
  have hC := T.cap
  have hR := T.base
  have hr : 0 < R := by linarith
  have h := T.run S (t-u) (by omega)
  rw [Nat.add_sub_of_le (by omega : u ≤ t)] at h
  have h1 : 2/R ≤ 1 := (div_le_one hr).mpr (by linarith)
  have h2 : (2/R)^2*R ≤ 1 := by field_simp;linarith
  have h3 : (2/R)^(t-u) * R^d ≤ 1 := calc
    _ ≤ (2/R)^(2*d)*R^d := by
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by positivity) h1 (by omega)) (by positivity)
    _ = ((2/R)^2*R)^d := by rw [pow_mul,mul_pow]
    _ ≤ 1 := pow_le_one₀ (by positivity) h2
  linarith only [h,mul_le_mul_of_nonneg_left h3 hC]

/-- The set of parameters tested at a history may depend on that
history. Only its cardinal bound enters this estimate. -/
theorem final_tail {t : ℕ} (ht : t ≤ r) (hu : u+2*d ≤ t) (b : ℕ) :
    prob (fun x => T.safe t x ∧ ∃ i, j+b ≤ T.level t x i) * R^b ≤ 3*C := by
  let H (x : Fin r → D) := T.safe t x ∧ ∃ i, j+b ≤ T.level t x i
  have hh (x : Fin r → D) :
      ∃ S : Finset E, H x → ∃ i ∈ S, j+b ≤ T.level t x i := by
    by_cases h : H x
    · obtain ⟨i,hi⟩ := h.2
      exact ⟨{i},fun _ => ⟨i,mem_singleton_self _,hi⟩⟩
    · exact ⟨∅,fun h' => (h h').elim⟩
  choose A hA using hh
  let S := univ.biUnion A
  have hR := T.base
  have hw (x : Fin r → D) : R^b*flag (H x) ≤ T.wealth S t x := by
    by_cases h : H x
    · obtain ⟨i,hi,he⟩ := hA x h
      have hm : i ∈ S := mem_biUnion.mpr ⟨x,mem_univ _,hi⟩
      have hn := single_le_sum (f := fun i => credit R j (T.safe t x) (T.level t x i))
        (fun _ _ => credit_nonneg (by linarith) _ _ _) hm
      apply le_trans _ hn
      rw [flag,ite_eq_left h,mul_one,credit,ite_eq_left (And.intro h.1 (by omega))]
      exact pow_le_pow_right₀ (by linarith) (by omega)
    · rw [flag,ite_eq_right h,mul_zero]
      exact sum_nonneg (fun _ _ => credit_nonneg (by linarith) _ _ _)
  have he := (mean_mono hw).trans (T.run_le S ht hu)
  rw [mean_mul,mul_comm] at he
  exact he

end Chance.Trial
end ConnectedDS
