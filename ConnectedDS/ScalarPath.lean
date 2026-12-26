module

public import ConnectedDS.StripFront
public import ConnectedDS.WordPath
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Filter Polynomial
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace PathPoly
variable {n : ℕ}

/-- Scalar paths with off-diagonal weight three. -/
@[expose] def scalar (v : Fin n → ℤ) : Strip Unit n where
  data i := row (v i)
  link _ := (3 : ℝ) • (1 : Matrix Unit Unit ℝ)
  gram i := by
    rw [transpose_smul,transpose_one,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul]
    norm_num [row]

theorem scalar_polys (v : Fin n → ℤ) :
    (scalar v).polys = path (List.ofFn v) := by
  rw [Strip.polys,path,List.map_ofFn]
  rfl

theorem scalar_adj (v : Fin n → ℤ) (i j : Fin n) :
    (scalar v).adj (i,()) (j,()) =
      if i = j then 1 + 3 * (v i : ℝ)
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 3 else 0 := by
  simp [scalar,Strip.adj,row,or_iff_not_imp_left]
  split_ifs <;> first | rfl | tauto

theorem scalar_value (v : Fin n → ℤ) (hn : 0 < n) :
    ∀ᶠ t : ℝ in atTop, ((scalar v).mat t).det = ev t (K (List.ofFn v)) ∧
      compression ((scalar v).mat t) (Strip.first Unit n) =
        (ev t (K (List.ofFn v).tail) / ev t (K (List.ofFn v))) • (1 : Matrix Unit Unit ℝ) := by
  have ht : (path (List.ofFn v)).2 = K (List.ofFn v).tail := by
    cases n with
    | zero => omega
    | succ m => rw [List.ofFn_succ,path_tail,List.tail_cons]
  filter_upwards [(scalar v).front] with t h
  have hd := h.det
  have hc := h.top
  rw [scalar_polys,Fintype.card_unit,pow_one] at hd
  rw [scalar_polys,ht] at hc
  exact ⟨hd,hc⟩

theorem suffix_scalar (v : Fin (n+1) → ℤ) :
    (scalar v).suffix = scalar (fun i : Fin n => v i.succ) := rfl

end PathPoly
end ConnectedDS
