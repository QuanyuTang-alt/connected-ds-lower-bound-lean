module

public import ConnectedDS.AddressTransfer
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

variable {d : ℕ}

@[expose] def num (x : Fin d → ℝ) := ∑ i, 2^i.val * x i

theorem num_nat (x : Fin d → ℝ) (h : ∀ i, Binary (x i)) : ∃ n : ℕ, num x = ↑n := by
  let f (i : Fin d) := if x i = 0 then (0:ℕ) else 1
  refine ⟨∑ i, 2^i.val * f i,?_⟩
  rw [num,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  rcases h i with e|e <;> simp [f,e]

theorem num_succ (x : Fin (d+1) → ℝ) : num x = x 0 + 2*num (fun i : Fin d => x i.succ) := by
  simp only [num,Fin.sum_univ_succ,Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ',
    mul_assoc,← mul_sum]

theorem num_inj (x y : Fin d → ℝ) (hx : ∀ i, Binary (x i)) (hy : ∀ i, Binary (y i))
    (he : num x = num y) : x = y := by
  induction d with
  | zero => funext i;exact Fin.elim0 i
  | succ d ih =>
    have h1 (i : Fin d) := hx i.succ
    have h2 (i : Fin d) := hy i.succ
    rw [num_succ,num_succ y] at he
    have h0 : x 0 = y 0 := by
      obtain ⟨n,hn⟩ := num_nat _ h1
      obtain ⟨m,hm⟩ := num_nat _ h2
      rw [hn,hm] at he
      rcases hx 0 with h|h <;> rcases hy 0 with g|g <;> rw [h,g] at he ⊢
      all_goals norm_cast at he;omega
    rw [h0] at he
    have ht := ih _ _ h1 h2 (by linarith)
    exact funext (Fin.cases h0 (fun i => congrFun ht i))

end Cells
end ConnectedDS
