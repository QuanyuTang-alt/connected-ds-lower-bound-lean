module

public import ConnectedDS.PathRealization
public import ConnectedDS.Transfer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Filter Polynomial
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Scheme
open PathPoly
variable {S : Scheme}

@[expose] def pathFactor (s : List ℤ) (cut : Bool) :=
  if cut then K s.tail else K s

@[expose] def pathValue (s : List ℤ) (cut : Bool) (t : ℝ) :=
  if cut then ev t (K s.tail.tail) / ev t (K s.tail)
  else ev t (K s.tail) / ev t (K s)

@[expose] def pathPad (n : ℕ) (cut : Bool) : ℤ[X] := (if cut then Y else 1) * U^(6*n)

theorem scalarProfile {n : ℕ} (v : Fin n → ℤ) (cut : Bool) (hn : 2 ≤ n) :
    Profile (gramPencil (pathMatrix v cut)) (start n cut)
      (pathFactor (List.ofFn v) cut * (if cut then Y else 1))
      (pathValue (List.ofFn v) cut) := by
  cases cut
  · simp only [pathFactor,Bool.false_eq_true,↓reduceIte,mul_one]
    exact path_full v (by omega)
  · simp only [pathFactor,↓reduceIte,mul_comm _ Y]
    exact path_cut v hn

theorem pathProfile (h : 1024 ≤ S.g) (u : Word S.g S.d S.B) (cut : Bool) (hn : 2 ≤ S.n) :
    Realized (S.pathRect h u cut) (start S.steps cut)
      (pathFactor (Word.rows u) cut * pathPad S.n cut) (pathValue (Word.rows u) cut) := by
  obtain ⟨ha,hb⟩ := S.path_card
  have hc : Fintype.card S.PathCols = Fintype.card S.PathRows + 6*S.n := by omega
  exact Profile.transfer (A := S.pathRect h u cut)
    (q := pathFactor (Word.rows u) cut * pathPad S.n cut)
    (scalarProfile (Word.entry u) cut hn) (pathRect_gram h u cut) hc
    (mul_assoc _ _ _).symm

end Scheme
end ConnectedDS
