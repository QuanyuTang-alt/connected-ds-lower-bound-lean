module

public import ConnectedDS.Mix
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

@[expose] def digit (n : ℕ) : ℕ → Prop
  | 0 => n % 2 = 1
  | i+1 => digit (n/2) i

theorem expand (d n : ℕ) (hn : n < 2^d) :
    (∑ i : Fin d, 2^i.val * ind (digit n i.val)) = (n : ℝ) := by
  induction d generalizing n with
  | zero =>
    have he : n = 0 := by simpa using hn
    simp [he]
  | succ d ih =>
    rw [pow_succ] at hn
    rw [Fin.sum_univ_succ]
    have he : ind (digit n 0) = ↑(n%2) := by
      by_cases hh : n%2 = 1
      · simp [digit,hh]
      · have hx : n%2 = 0 := by omega
        simp [digit,hx]
    rw [Fin.val_zero,he]
    simp only [pow_zero,one_mul,Fin.val_succ,digit,pow_succ',mul_assoc,← mul_sum]
    rw [ih (n/2) (by omega)]
    exact_mod_cast Nat.mod_add_div n 2

variable {V : Type}

@[expose] def tag (x : V → ℝ) (n : V → ℕ) (i : ℕ) (v : V) := x v * ind (digit (n v) i)
@[expose] def coord (x : V → ℝ) (n : V → ℕ) (v : V) := x v * n v

theorem tag_sub (x : V → ℝ) (n : V → ℕ) (i : ℕ) (v : V) (h : tag x n i v = 1) :
    x v = 1 := by
  unfold tag ind at h
  split at h <;> simp_all

theorem coord_expand (x : V → ℝ) (n : V → ℕ) {d : ℕ} (hn : ∀ v, n v < 2^d) :
    coord x n = ∑ i : Fin d, ((2:ℝ)^i.val) • tag x n i.val := by
  funext v
  simp only [coord,tag,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [← expand d _ (hn v),mul_sum]
  apply sum_congr rfl
  intros; ring

theorem coord_step (x : V → ℝ) (n : V → ℕ) (c : ℕ) :
    coord x (fun v => n v + c) = coord x n + (c:ℝ) • x := by
  funext v; simp [coord]; ring

end Cells
end ConnectedDS
