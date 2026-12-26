module

public import ConnectedDS.FiberCount
public import ConnectedDS.Response
public import ConnectedDS.PatternCard
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Finset Polynomial
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Patterns

theorem height_cap (n : ℕ) :
    ((n:ℝ)+1)^2 * ((Nat.factorial n : ℝ)*2^n) ≤ (2:ℝ)^((n+2)^2) := by
  have h : (n:ℝ)+1 ≤ (2:ℝ)^n := by exact_mod_cast small_pow n
  have h' : (n:ℝ) ≤ (2:ℝ)^n := by linarith
  have hf : (Nat.factorial n : ℝ) ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
  calc
    _ ≤ ((2:ℝ)^n)^2 * (((2:ℝ)^n)^n*2^n) := by gcongr; exact hf.trans (by gcongr)
    _ ≤ _ := by
      rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
      gcongr <;> nlinarith

theorem cost_bound {a b n : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    (a*a+(b+2)^2*(a*a)+2)*(a*a*b+1) ≤ (n+2)^8 := by
  calc
    _ ≤ (n*n+(n+2)^2*(n*n)+2)*(n*n*n+1) := by gcongr
    _ ≤ _ := by
      nlinarith [Nat.zero_le (n^8),Nat.zero_le (n^7),Nat.zero_le (n^6),Nat.zero_le (n^5),
        Nat.zero_le (n^4),Nat.zero_le (n^3)]

theorem marking_card (V K : Type) [Fintype V] [DecidableEq V] [Fintype K] :
    Fintype.card (SimpleGraph V × (K → Set V)) =
      2^((Fintype.card V).choose 2 + Fintype.card V * Fintype.card K) := by
  rw [Fintype.card_prod,graph_card,Fintype.card_fun,Fintype.card_set,pow_add,pow_mul]

end Patterns
end ConnectedDS
