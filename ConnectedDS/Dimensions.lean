module

public import ConnectedDS.DeviceWidth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Real Filter Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Sizing

open Reader Input
variable {N y k n r q : ℕ}

variable {s w v : ℕ} {S : Scheme}

structure Dimensions (N k n s w v : ℕ) : Prop where
  exact_order : n + 3*centres k + (3*s + w) = N
  window : Window n k
  enough : centres k < n
  tiny : (N:ℝ)-n ≤ N/100000
  gap : (N:ℝ) - ((n-centres k:ℕ):ℝ) ≤ allowance v*N/√(log N)
  room : s+1 ≤ N

theorem allocate (g : Gauge N y k) (h : S.Rounded N) (hs : s ≤ v*S.r)
    (hw : (w:ℝ) ≤ width N) (ht : (100000*allowance v)*width N ≤ N) :
    ∃ n, Dimensions N k n s w v := by
  have he := total_loss g h hs hw
  have hh : ((4*centres k + 3*s + w:ℕ):ℝ) ≤ N/100000 := by linarith only [he,ht]
  have hb : 4*centres k + 3*s + w < N := by
    have hz : ((4*centres k + 3*s + w:ℕ):ℝ) < N := by linarith only [g.pos,hh]
    exact_mod_cast hz
  let n := N - (3*centres k + (3*s+w))
  have h1 : n + 3*centres k + (3*s+w) = N := by unfold n;omega
  have h2 : centres k < n := by omega
  have h3 : (N:ℝ)-n ≤ N/100000 := by
    have hv : N ≤ n+(4*centres k+3*s+w) := by omega
    exact le_trans (sub_le_iff_le_add'.mpr (by exact_mod_cast hv)) hh
  refine ⟨n,h1,g.fits (by omega) h3,h2,h3,?_,by omega⟩
  rw [mul_div_assoc,← width]
  refine le_trans (sub_le_iff_le_add'.mpr ?_) he
  exact_mod_cast (by omega : N ≤ (n-centres k)+(4*centres k+3*s+w))

end Sizing
end ConnectedDS
