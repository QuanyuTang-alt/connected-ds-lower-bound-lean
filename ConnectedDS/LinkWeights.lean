module

public import ConnectedDS.Rectangle
public import ConnectedDS.WeightExistence
public import ConnectedDS.Numerators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Links
open QuaternionWord
abbrev Side := Index ⊕ Index
abbrev Edge := Index × Index
abbrev LinkCol := Side ⊕ Edge

/-- Total weight of the shared columns incident at one coordinate. -/
@[expose] def total (A : M) (x : Side) : ℕ :=
  match x with
  | .inl i => ∑ j, (A i j).natAbs
  | .inr j => ∑ i, (A i j).natAbs

@[expose] def columnWeight (A : M) (L : ℕ) : LinkCol → ℕ
  | .inl x => 12 * L - total A x
  | .inr (i,j) => (A i j).natAbs

@[expose] def sgn (z : ℤ) : ℝ := if 0 ≤ z then 1 else -1

@[expose] def sign (A : M) (x : Side) : LinkCol → ℝ
  | .inl y => if x = y then 1 else 0
  | .inr (i,j) =>
    match x with
    | .inl l => if l = i then 1 else 0
    | .inr r => if r = j then sgn (A i j) else 0

theorem sign_value (A : M) (x : Side) (g : LinkCol) : SignValue (sign A x g) := by
  rcases g with y | ⟨i,j⟩ <;> cases x <;> simp only [sign,sgn] <;>
    split_ifs <;> norm_num [SignValue]

theorem sgn_mul (z : ℤ) : sgn z * z.natAbs = z := by
  rw [Nat.cast_natAbs,Int.cast_abs,sgn]
  split
  · rename_i h
    rw [abs_of_nonneg (by exact_mod_cast h : (0 : ℝ) ≤ z),one_mul]
  · rename_i h
    rw [abs_of_neg (by exact_mod_cast (lt_of_not_ge h) : (z : ℝ) < 0),neg_one_mul,neg_neg]

@[simp] theorem sgn_sq (z : ℤ) : sgn z * sgn z = 1 := by
  unfold sgn
  split <;> norm_num

theorem symbol_abs {j : ℕ} (v : Fin (2^j)) (i l : Index) :
    ((symbolMatrix v) i l).natAbs ≤ 5^j := by
  have hh := gram_entry_bound (gram_symbol v) i l
  rw [← Nat.cast_le (α := ℤ),Int.natCast_natAbs]
  simpa using hh

theorem total_le {j : ℕ} (v : Fin (2^j)) (x : Side) :
    total (symbolMatrix v) x ≤ 12 * 5^j := by
  have h : (∑ _ : Index, (5 : ℕ)^j) ≤ 12 * 5^j := by
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,Index]
    omega
  cases x <;> exact le_trans (sum_le_sum (fun _ _ => symbol_abs v _ _)) h

theorem bounded {j : ℕ} (v : Fin (2^j)) (c : LinkCol) :
    columnWeight (symbolMatrix v) (5^j) c ≤ 13 * 5^j := by
  rcases c with x | ⟨i,l⟩
  · rw [columnWeight]; omega
  · rw [columnWeight]; have := symbol_abs v i l; omega

end Links

namespace Scheme
open QuaternionWord Links
variable {S : Scheme}

@[expose] def chainArray (S : Scheme) (h : 1024 ≤ S.g) :
    Rectangle (2^S.j) S.d Side LinkCol where
  weight v := columnWeight (symbolMatrix v) S.L
  sign v := Links.sign (symbolMatrix v)
  signed _ := sign_value _
  matrix v c := Classical.choice (weights_exist h _ (bounded v c))

end Scheme
end ConnectedDS
