module

public import ConnectedDS.SymbolChain
public import ConnectedDS.Quadratic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Filter
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace QuaternionWord
open PathPoly
variable {j r d B : ℕ}

theorem chain_reflects (v : Fin r → Fin (2^j)) : (chain v).Reflects := by
  constructor
  · intro i; rfl
  · intro i l he
    have hi : l.rev.val % 2 = i.val % 2 := by simp only [Fin.val_rev]; omega
    simp only [chain,layerData,hi]
  · intro i
    by_cases he : i.val % 2 = 0 <;> simp [chain,layerData,layerLink,he,symbol_mul']
  · intro i he
    have hi : i.val % 2 ≠ 0 := by omega
    simp [chain,layerLink,hi]

theorem chain_product (u : Word (2^j) d B) :
    (chain (Word.symbol u)).links = (product u).map (Int.castRingHom ℝ) := by
  rw [layer_product, product, Word.symbols]
  generalize List.ofFn (Word.symbol u) = s
  induction s with
  | nil =>
    rw [List.map_nil,List.map_nil,List.prod_nil,List.prod_nil]
    exact (Matrix.map_one _ (map_zero _) (map_one _)).symm
  | cons a s ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,Matrix.map_mul,ih]
    rfl

/-- The diagonal component is independent of the list. The
end-to-end contribution reads one integer coordinate. -/
theorem response (u : Word (2^j) d B) (ν : Index) (hn : 0 < B*(d*2^j)) :
    let r := B*(d*2^j)
    let A := chain (Word.symbol u)
    ∀ᶠ t : ℝ in atTop,
      (A.mat t).det = (ev t (Q j r))^4 ∧
      responseAt (A.mat t) (A.ends ν 0) =
        2 * (ev t (P j r) / ev t (Q j r)) +
        2 * (((ev t T)^(2*r-1) / ev t (Q j r)) * (product u ν 0 : ℝ)) := by
  let v := Word.symbol u
  filter_upwards [(chain v).front, (chain v).ends_value (chain_reflects v)
    (show 0 < 2*(B*(d*2^j)) by omega) ν 0] with t hf he
  have hd := hf.det
  rw [chain_polys] at he hd
  unfold v at he
  rw [chain_product] at he
  exact ⟨by simpa [Index] using hd,he⟩

end QuaternionWord
end ConnectedDS
