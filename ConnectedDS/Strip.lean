module

public import ConnectedDS.Continuant
public import ConnectedDS.CoefficientLists
public import ConnectedDS.BlockFront
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Filter Polynomial
open scoped Classical
noncomputable section
namespace ConnectedDS

/-- Tridiagonal layers of equal width, including the scalar case.
The last matrix is a terminal selector and does not enter the operator. -/
structure Strip (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) where
  data : Fin n → ℤ × ℤ
  link : Fin n → Matrix I I ℝ
  gram : ∀ i, link i * (link i)ᵀ = ((data i).2 : ℝ) • (1 : Matrix I I ℝ)

namespace Strip
open PathPoly
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

@[expose] def first (I : Type) [DecidableEq I] (n : ℕ) : Matrix (Fin n × I) I ℝ :=
  Matrix.of fun x i => if x.1.val = 0 then (1 : Matrix I I ℝ) x.2 i else 0

@[expose] def last (S : Strip I n) : Matrix (Fin n × I) I ℝ :=
  Matrix.of fun x i => if x.1.val+1 = n then S.link x.1 x.2 i else 0

@[expose] def adj (S : Strip I n) : Matrix (Fin n × I) (Fin n × I) ℝ :=
  Matrix.of fun x y =>
    if x.1 = y.1 then (S.data x.1).1 * (1 : Matrix I I ℝ) x.2 y.2
    else if x.1.val + 1 = y.1.val then S.link x.1 x.2 y.2
    else if y.1.val + 1 = x.1.val then S.link y.1 y.2 x.2 else 0

@[expose] def mat (S : Strip I n) (t : ℝ) :=
  ev t Y • (1 : Matrix (Fin n × I) (Fin n × I) ℝ) - ev t T • S.adj

@[expose] def suffix (S : Strip I (n+1)) : Strip I n where
  data i := S.data i.succ
  link i := S.link i.succ
  gram i := S.gram i.succ

@[expose] def polys (S : Strip I n) := cont (List.ofFn S.data)
@[expose] def links (S : Strip I n) := (List.ofFn S.link).prod

theorem adj_symm (S : Strip I n) : S.adjᵀ = S.adj := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [adj,transpose_apply,of_apply,Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    simp [eq_comm]
  · simp only [hij,Ne.symm hij,↓reduceIte]
    split_ifs <;> first | rfl | omega

omit [Fintype I] [DecidableEq I] in
@[expose] def splitHead (I : Type) (n : ℕ) : (I ⊕ (Fin n × I)) ≃ (Fin (n+1) × I) where
  toFun := Sum.elim (fun i => (0,i)) (fun x => (x.1.succ,x.2))
  invFun x := Fin.cases (.inl x.2) (fun i => .inr (i,x.2)) x.1
  left_inv := by rintro (i|⟨i,a⟩) <;> simp
  right_inv := by
    rintro ⟨i,a⟩
    cases i using Fin.cases <;> simp

omit [Fintype I] in
theorem split_first :
    (first I (n+1)).submatrix (splitHead I n) id = fromRows 1 0 := by
  ext (i|⟨j,i⟩) l <;> simp [first,splitHead]

theorem split_last (S : Strip I (n+2)) :
    S.last.submatrix (splitHead I (n+1)) id = fromRows 0 S.suffix.last := by
  ext (i|⟨j,i⟩) l <;> simp [last,splitHead,suffix]

theorem split_last_single (S : Strip I 1) :
    S.last.submatrix (splitHead I 0) id = fromRows (S.link 0) 0 := by
  ext (i|⟨j,i⟩) l
  · simp [last,splitHead]
  · exact Fin.elim0 j

theorem polys_succ (S : Strip I (n+1)) :
    S.polys = (factor (S.data 0).1 * S.suffix.polys.1 -
      C (S.data 0).2 * T^2 * S.suffix.polys.2, S.suffix.polys.1) := by
  rw [polys,List.ofFn_succ,cont_cons]
  rfl

theorem links_succ (S : Strip I (n+1)) : S.links = S.link 0 * S.suffix.links := by
  rw [links,List.ofFn_succ,List.prod_cons]
  rfl

end Strip
end ConnectedDS
