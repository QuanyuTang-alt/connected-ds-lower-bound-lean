module

public import ConnectedDS.Strip
public import ConnectedDS.WordProduct
public import ConnectedDS.Chains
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
variable {j r : ℕ}

@[expose] def symbol (v : Fin (2^j)) : Matrix Index Index ℝ :=
  (symbolMatrix v).map (Int.castRingHom ℝ)

theorem symbol_mul (v : Fin (2^j)) :
    symbol v * (symbol v)ᵀ = (weight j : ℝ) • (1 : Matrix Index Index ℝ) := by
  have he := congrArg (fun A : M => A.map (Int.castRingHom ℝ)) (gram_symbol' v)
  simp only [Matrix.map_mul] at he
  refine he.trans ?_
  ext a b
  change ((5^j * (1 : M) a b : ℤ) : ℝ) = _
  simp [weight,Matrix.one_apply]

theorem symbol_mul' (v : Fin (2^j)) :
    (symbol v)ᵀ * symbol v = (weight j : ℝ) • (1 : Matrix Index Index ℝ) := by
  have he := congrArg (fun A : M => A.map (Int.castRingHom ℝ)) (gram_symbol v)
  simp only [Matrix.map_mul] at he
  refine he.trans ?_
  ext a b
  change ((5^j * (1 : M) a b : ℤ) : ℝ) = _
  simp [weight,Matrix.one_apply]

@[expose] def layerData (j : ℕ) (i : Fin (2*r)) : ℤ × ℤ :=
  (PathPoly.diagonal j, if i.val % 2 = 0 then weight j else 1)

@[expose] def layerLink (v : Fin r → Fin (2^j)) (i : Fin (2*r)) :=
  if i.val % 2 = 0 then symbol (v ⟨i.val/2,by omega⟩) else 1

@[expose] def chain (v : Fin r → Fin (2^j)) : Strip Index (2*r) where
  data := layerData j
  link := layerLink v
  gram i := by
    by_cases h : i.val % 2 = 0 <;> simp [layerData,layerLink,h,symbol_mul]

theorem layer_entries (j r : ℕ) :
    List.ofFn (layerData (r := r) j) = layers j r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change List.ofFn (n := 2*r+2) _ = _
    rw [List.ofFn_succ,List.ofFn_succ,layers,← ih]
    simp [layerData]
    funext i
    simp only [layerData,show (i.val+1+1) % 2 = i.val % 2 by omega]

theorem layer_product (v : Fin r → Fin (2^j)) :
    (chain v).links = ((List.ofFn v).map symbol).prod := by
  induction r with
  | zero => simp [Strip.links]
  | succ r ih =>
    change (List.ofFn (n := 2*r+2) (layerLink v)).prod = _
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ (f := v)]
    have he : (fun i : Fin (2*r) => layerLink v i.succ.succ) =
        layerLink (fun i : Fin r => v i.succ) := by
      funext i
      simp only [layerLink,Fin.val_succ]
      have h1 : (i.val+1+1) % 2 = i.val % 2 := by omega
      have h2 : (i.val+1+1)/2 = i.val/2+1 := by omega
      simp only [h1]
      split
      · congr 3
      · rfl
    erw [he,List.prod_cons,List.prod_cons]
    have h0 : layerLink v 0 = symbol (v 0) := by
      simp [layerLink]
    have h1 : layerLink v (Fin.succ 0) = 1 := rfl
    erw [h0,h1,Matrix.one_mul,List.map_cons,List.prod_cons,← ih]
    rfl

theorem chain_polys (v : Fin r → Fin (2^j)) :
    (chain v).polys = (Q j r, P j r) := by
  rw [Strip.polys,chain]
  simp only [layer_entries,Q,P]

end QuaternionWord
end ConnectedDS
