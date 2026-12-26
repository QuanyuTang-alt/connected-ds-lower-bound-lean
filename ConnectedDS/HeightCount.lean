module

public import ConnectedDS.Height
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Polynomial Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Patterns
variable {I : Type} {d b : ℕ}

theorem box_count {s : Finset I} {p : I → ℤ[X]} (hp : Set.InjOn p s)
    (hb : ∀ i ∈ s, Fits (p i) d ((2 : ℝ)^b)) : s.card ≤ 2^((b+2)*(d+1)) := by
  have ht (i : ↥s) (j : ℕ) : |(p i).coeff j| ≤ (2:ℤ)^b := by
    exact_mod_cast (hb i i.property).coeff j
  let f : ↥s → Fin (d+1) → Fin (2^(b+2)) := fun i j =>
    ⟨((p i).coeff j + 2^b).toNat,by
      have h1 := abs_le.mp (ht i j)
      have h2 : (0 : ℤ) < 2^b := by positivity
      rw [pow_add]
      norm_num
      omega⟩
  have hf : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    apply hp i.property j.property
    ext k
    by_cases hk : k < d+1
    · have hh := congrArg Fin.val (congrFun he ⟨k,hk⟩)
      dsimp only [f] at hh
      have h1 := abs_le.mp (ht i k)
      have h2 := abs_le.mp (ht j k)
      omega
    · rw [coeff_eq_zero_of_natDegree_lt ((hb i i.property).deg.trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt ((hb j j.property).deg.trans_lt (by omega))]
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,pow_mul] using
    Fintype.card_le_of_injective f hf

end Patterns
end ConnectedDS
