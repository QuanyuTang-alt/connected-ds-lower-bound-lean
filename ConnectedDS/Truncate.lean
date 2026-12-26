module

public import ConnectedDS.CompareWaves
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

@[expose] def linear (a : ℝ) : ℝ[X] := 1 - C a * X

namespace Probe

@[expose] def peak (A : Probe U K n T) := A.r.E.val A.r.o

@[expose] def topProd (A : Probe U K n T) (i j : K) :=
  A.r.E.vec A.r.o (A.v i) * A.r.E.vec A.r.o (A.v j)

@[expose] def truncation (A : Probe U K n T) (P : ℝ) (m : ℕ) (i j : K) : ℝ[X] :=
  ∑ d ∈ range (m+1), C (A.moments d i j/P^d) * X^d

@[expose] def leading (A : Probe U K n T) (P : ℝ) (m : ℕ) (i j : K) : ℝ[X] :=
  C ((A.peak/P)^(m+1) * A.topProd i j) * X^(m+1)

@[expose] def raw (A B : Probe U K n T) (P : ℝ) (m : ℕ) (i j : K) : ℝ[X] :=
  linear (A.peak/P) * (linear (B.peak/P) * (A.truncation P m i j - B.truncation P m i j)) +
    linear (B.peak/P) * A.leading P m i j - linear (A.peak/P) * B.leading P m i j

@[expose] def test (A B : Probe U K n T) (P g : ℝ) (m : ℕ) (i j : K) : ℝ[X] :=
  C (if i = j then 1 else (P*g)⁻¹) * A.raw B P m i j

theorem coeff_truncation (A : Probe U K n T) (P : ℝ) (i j : K) (hr : r ≤ m) :
    (A.truncation P m i j).coeff r = A.moments r i j/P^r := by
  rw [truncation,finsetSum_coeff,sum_eq_single_of_mem r (mem_range.mpr (by omega))]
  · simp
  intro d _ hd
  simp [Ne.symm hd]

theorem degree_truncation (A : Probe U K n T) (P : ℝ) (m : ℕ) (i j : K) :
    (A.truncation P m i j).natDegree ≤ m := by
  apply natDegree_sum_le_of_forall_le
  intro d hd
  exact natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X_pow];have := mem_range.mp hd;omega)

theorem degree_leading (A : Probe U K n T) (P : ℝ) (m : ℕ) (i j : K) :
    (A.leading P m i j).natDegree ≤ m+1 := natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X_pow, zero_add])

theorem degree_linear (a : ℝ) : (linear a).natDegree ≤ 1 := by
  apply (natDegree_sub_le _ _).trans
  exact max_le (by simp) (natDegree_mul_le.trans (by simp))

theorem degree_test (A B : Probe U K n T) (P g : ℝ) (m : ℕ) (i j : K) :
    (A.test B P g m i j).natDegree ≤ m+2 := by
  unfold test raw
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add]
  apply (natDegree_sub_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
  · have hd := natDegree_sub_le (A.truncation P m i j) (B.truncation P m i j)
    have hh := hd.trans (max_le (A.degree_truncation ..) (B.degree_truncation ..))
    exact (natDegree_mul_le.trans (Nat.add_le_add (degree_linear _) (natDegree_mul_le.trans
      (Nat.add_le_add (degree_linear _) hh)))).trans (by omega)
  · exact (natDegree_mul_le.trans (Nat.add_le_add (degree_linear _) (A.degree_leading ..))).trans (by omega)
  · exact (natDegree_mul_le.trans (Nat.add_le_add (degree_linear _) (B.degree_leading ..))).trans (by omega)

end Probe

theorem first_coeff (a : ℝ) (q : ℝ[X]) (h : ∀ k, k < r → q.coeff k = 0) :
    (linear a * q).coeff r = q.coeff r := by
  rw [linear,sub_mul,one_mul,mul_assoc,coeff_sub,coeff_C_mul]
  cases r with
  | zero => simp
  | succ r => rw [coeff_X_mul,h r (by omega),mul_zero,sub_zero]

namespace Probe

theorem below_leading (A : Probe U K n T) (P : ℝ) (i j : K) (hr : r ≤ m) :
    (A.leading P m i j).coeff r = 0 := by
  rw [leading,coeff_C_mul_X_pow]
  split <;> first | rfl | omega

theorem below_scaled (A : Probe U K n T) (a P : ℝ) (i j : K) (hr : r ≤ m) :
    (linear a * A.leading P m i j).coeff r = 0 := by
  rw [first_coeff,below_leading _ _ _ _ hr]
  exact fun k hk => below_leading _ _ _ _ (by omega)

theorem coeff_raw (A B : Probe U K n T) (P : ℝ) (i j : K) (hr : r ≤ m)
    (he : ∀ k, k < r → A.moments k i j = B.moments k i j) :
    (A.raw B P m i j).coeff r = (A.moments r i j-B.moments r i j)/P^r := by
  let Q := A.truncation P m i j - B.truncation P m i j
  have hq (k : ℕ) (hk : k < r) : Q.coeff k = 0 := by
    unfold Q
    rw [coeff_sub,coeff_truncation _ _ _ _ (by omega),
      coeff_truncation _ _ _ _ (by omega),he k hk,sub_self]
  have hl (k : ℕ) (hk : k < r) : (linear (B.peak/P) * Q).coeff k = 0 := by
    rw [first_coeff _ _ (fun a ha => hq _ (ha.trans hk)),hq k hk]
  rw [raw,coeff_sub,coeff_add,below_scaled _ _ _ _ _ hr,below_scaled _ _ _ _ _ hr,
    add_zero,sub_zero,first_coeff _ _ hl,first_coeff _ _ hq]
  unfold Q
  rw [coeff_sub,coeff_truncation _ _ _ _ hr,coeff_truncation _ _ _ _ hr,sub_div]

end Probe
end Reader
end ConnectedDS
