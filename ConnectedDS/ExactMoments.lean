module

public import ConnectedDS.Truncate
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

variable {U K L : Type} [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K]
    [Fintype L] [DecidableEq L] {p : L × K → ℕ} {α : L × K → ℝ}
    {f f' : L × K → U} {v : K → U} {n P b D g W : ℝ} {o : L}

variable {T R ρ η τ κ d : ℝ}

open Polynomial
variable {A B : Probe U K n T} {i j : K} {m r : ℕ} {t : ℝ}

namespace Probe

theorem moment_integral (A : Probe U K n T) (r : ℕ) (i j : K) :
    ∃ z : ℤ, A.moments r i j = z := by
  obtain ⟨M,h⟩ := A.r.binary.integer
  refine ⟨(M^r) (A.v i) (A.v j),?_⟩
  rw [moments,submatrix_apply,h,← Matrix.map_pow]
  rfl

theorem moment_exact (A B : Probe U K n T) (r : ℕ) (i j : K)
    (h : |A.moments r i j - B.moments r i j| < 1) :
    A.moments r i j = B.moments r i j := by
  obtain ⟨x,hx⟩ := A.moment_integral r i j
  obtain ⟨y,hy⟩ := B.moment_integral r i j
  rw [hx,hy,abs_lt] at h
  have h' : -(1:ℤ) < x-y ∧ x-y < 1 := by exact_mod_cast h
  rw [hx,hy,show x=y by omega]

theorem small_coeff (A B : Probe U K n T) (i j : K)
    (hp : 1 ≤ P) (hg : 1 ≤ g) (hm : 10 ≤ m)
    (h : ∀ k, k ≤ 10 → P^10*(P*g)*|(A.test B P g m i j).coeff k| < 1) :
    ∀ k, k ≤ 10 → A.moments k i j = B.moments k i j := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have hp' : 0 < P := by linarith
    have hg' : 0 < g := by linarith
    have hc := h k hk
    have hd := A.coeff_raw B P i j (hk.trans hm) (fun r hr => ih r hr (by omega))
    rw [test,coeff_C_mul,hd,abs_mul,abs_div,abs_of_pos (pow_pos hp' k)] at hc
    have hm' := pow_le_pow_right₀ hp hk
    have hu : 1 ≤ P*g*|if i=j then 1 else (P*g)⁻¹| := by
      split
      · rw [abs_one,mul_one]; exact one_le_mul_of_one_le_of_one_le hp hg
      rw [abs_of_pos (by positivity),mul_inv_cancel₀ (by positivity)]
    apply A.moment_exact
    refine lt_of_le_of_lt ?_ hc
    calc
      _ = P^k*1*(|A.moments k i j-B.moments k i j| / P^k) := by field_simp
      _ ≤ P^10*(P*g*|if i=j then 1 else (P*g)⁻¹|)*
          (|A.moments k i j-B.moments k i j| / P^k) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hm' hu zero_le_one (by positivity)) (by positivity)
      _ = _ := by ring

end Probe

end Reader
end ConnectedDS
