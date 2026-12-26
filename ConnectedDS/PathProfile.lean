module

public import ConnectedDS.Profile
public import ConnectedDS.ScalarPath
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

/-- Erasing the first row also erases its Gram column, while
preserving the otherwise unchanged principal submatrix. -/
@[expose] def pathMatrix (v : Fin n → ℤ) (cut : Bool) : Matrix (Fin n × Unit) (Fin n × Unit) ℝ :=
  Matrix.of fun i j =>
    if cut = true ∧ (i.1.val = 0 ∨ j.1.val = 0) then 0 else (scalar v).adj i j

@[expose] def start (n : ℕ) (cut : Bool) : Fin n × Unit → ℝ :=
  fun i => if i.1.val = cut.toNat then 1 else 0

theorem path_full (v : Fin n → ℤ) (hn : 0 < n) :
    Profile (gramPencil (pathMatrix v false)) (start n false)
      (K (List.ofFn v)) (fun t => ev t (K (List.ofFn v).tail) / ev t (K (List.ofFn v))) := by
  have hx : start n false = (Strip.first Unit n).col () := by
    funext i
    simp [start,Matrix.col,Strip.first]
  have ha : pathMatrix v false = (scalar v).adj := by ext; simp [pathMatrix]
  rw [hx,ha]
  filter_upwards [scalar_value v hn] with t h
  refine ⟨h.1,?_⟩
  change responseAt ((scalar v).mat t) _ = _
  rw [response_column,h.2]
  simp

theorem cut_split (v : Fin (n+1) → ℤ) (t : ℝ) :
    (gramPencil (pathMatrix v true) t).submatrix (Strip.splitHead Unit n) (Strip.splitHead Unit n) =
    fromBlocks (ev t Y • (1 : Matrix Unit Unit ℝ)) 0 0
      ((scalar (fun i : Fin n => v i.succ)).mat t) := by
  ext (i|⟨i,a⟩) (j|⟨j,b⟩) <;>
    simp [gramPencil,Strip.splitHead,pathMatrix,Strip.mat,Strip.adj,scalar,Matrix.one_apply]
  intro he
  exact ((Fin.succ_ne_zero j) he.symm).elim

theorem cut_start (n : ℕ) :
    start (n+1) true ∘ Strip.splitHead Unit n =
      Sum.elim (0 : Unit → ℝ) ((Strip.first Unit n).col ()) := by
  funext x
  rcases x with i | ⟨i,a⟩ <;> simp [start,Strip.splitHead,Strip.first,Matrix.col]

theorem path_cut (v : Fin n → ℤ) (hn : 2 ≤ n) :
    Profile (gramPencil (pathMatrix v true)) (start n true)
      (Y * K (List.ofFn v).tail)
      (fun t => ev t (K (List.ofFn v).tail.tail) / ev t (K (List.ofFn v).tail)) := by
  cases n with
  | zero => omega
  | succ n =>
    let u := fun i : Fin n => v i.succ
    have hl : (List.ofFn v).tail = List.ofFn u := by rw [List.ofFn_succ,List.tail_cons]
    let e := Strip.splitHead Unit n
    filter_upwards [scalar_value u (by omega), (scalar u).front,
      eventually_ev_ne Y_monic.ne_zero] with t h hf hy
    rw [← det_submatrix_equiv_self e,← response_reindex _ _ e,cut_split,cut_start,hl]
    have hd : IsUnit (fromBlocks (ev t Y • (1 : Matrix Unit Unit ℝ)) 0 0
        ((scalar u).mat t)).det := by
      rw [det_fromBlocks_zero₂₁,det_smul,det_one,mul_one]
      exact ((isUnit_iff_ne_zero.mpr hy).pow _).mul hf.unit
    constructor
    · rw [det_fromBlocks_zero₂₁,det_smul,det_one,mul_one,Fintype.card_unit,pow_one,h.1,map_mul]
    · rw [response_skip _ _ hd,response_column,h.2]
      simp

end PathPoly
end ConnectedDS
