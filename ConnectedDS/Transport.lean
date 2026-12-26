module

public import ConnectedDS.Mirror
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Cells

variable {V W K : Type}

@[expose] def ind (p : Prop) : ℝ := if p then 1 else 0
theorem ind_binary (p : Prop) : Binary (ind p) := by unfold ind; split <;> simp [Binary]
@[simp] theorem ind_true {p : Prop} (h : p) : ind p = 1 := ite_eq_left h
@[simp] theorem ind_false {p : Prop} (h : ¬p) : ind p = 0 := ite_eq_right h

theorem ind_mul (p q : Prop) : ind p * ind q = ind (p ∧ q) := by
  by_cases hp : p <;> simp [ind,hp]

theorem col_eq (P : Marked V K) (i : K) (v : V) :
    P.cols.col i v = ind (v ∈ P.sets i) := by
  simp [Matrix.col,Marked.cols,incidence,marks,ind]

theorem adj_eq (P : Marked V K) (v w : V) :
    P.adj v w = ind (P.graph.Adj v w) := by
  simp [Marked.adj,SimpleGraph.adjMatrix_apply,ind]

theorem adj_binary (P : Marked V K) (v w : V) : Binary (P.adj v w) := by
  rw [adj_eq]; exact ind_binary _

theorem col_binary (P : Marked V K) (i : K) (v : V) : Binary (P.cols.col i v) := by
  rw [col_eq]; exact ind_binary _

theorem adj_flip (P : Marked V K) (v w : V) : P.adj v w = P.adj w v := by
  rw [adj_eq,adj_eq,P.graph.adj_comm]

variable [Fintype V] [Fintype W]

@[expose] def jet (P : Marked V K) : Bool × K → V → ℝ
  | (false,i) => P.cols.col i
  | (true,i) => P.adj *ᵥ P.cols.col i

omit [Fintype V] in
theorem cast_col (P : Marked V K) (i : K) (v : V) :
    P.cols.col i v = (Input.col P i v : ℝ) := by
  rw [col_eq]; simp [Input.col,Input.vec,ind]

theorem cast_next (P : Marked V K) (i : K) (v : V) :
    (P.adj *ᵥ P.cols.col i) v = (Input.nextCol P i v : ℝ) := by
  simp only [Marked.adj,Input.nextCol,mulVec,dotProduct,cast_col,
    Matrix.map_apply,Int.coe_castRingHom,Int.cast_sum,Int.cast_mul]

theorem jet_gram {P : Marked V K} {Q : Marked W K} (h : Input.EqualMoments P Q 2) :
    ∀ i j, jet P i ⬝ᵥ jet P j = jet Q i ⬝ᵥ jet Q j := by
  have hd : ∀ {I : Type} [Fintype I] (x y : I → ℤ),
      (∑ i, (x i : ℝ) * (y i : ℝ)) = (↑(x ⬝ᵥ y) : ℝ) := by
    intros; simp [dotProduct]
  rintro ⟨_|_,i⟩ ⟨_|_,j⟩ <;>
    simp only [jet,dotProduct,cast_col,cast_next] <;>
    rw [hd,hd] <;> simp only [h.zero i j,h.one i j,h.one' i j,h.two i j]

structure Transport (P : Marked V K) (Q : Marked W K) extends Subtype
    (fun u : Mirror V W => ∀ i, u.apply (P.cols.col i) = Q.cols.col i) where
  next : ∀ i, val.apply (P.adj *ᵥ P.cols.col i) = Q.adj *ᵥ Q.cols.col i

theorem transport_exists [Fintype K] {P : Marked V K} {Q : Marked W K}
    (hc : Fintype.card V = Fintype.card W) (h : Input.EqualMoments P Q 2) :
    Nonempty (Transport P Q) := by
  obtain ⟨u,hu⟩ := Mirror.exists_of_gram hc (jet_gram h)
  exact ⟨⟨⟨u,fun i => hu (false,i)⟩,fun i => hu (true,i)⟩⟩

end Cells
end ConnectedDS
