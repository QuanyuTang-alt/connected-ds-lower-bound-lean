module

public import ConnectedDS.CellSolo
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
variable {B : ℕ} {R K L D : Type}

structure Simple {I : Type} (A : Matrix I I ℝ) : Prop where
  binary : ∀ i j, Binary (A i j)
  diag : ∀ i, A i i = 0
  symm : ∀ i j, A i j = A j i

@[expose] def Simple.graph {I : Type} {A : Matrix I I ℝ} (h : Simple A) :
    SimpleGraph I where
  Adj i j := A i j = 1
  symm := by constructor;intro i j;rw [h.symm];exact id
  loopless := by constructor;intro i;rw [h.diag];exact zero_ne_one

theorem Binary.ind {x : ℝ} (h : Binary x) : Cells.ind (x = 1) = x := by
  rcases h with rfl|rfl <;> norm_num [Cells.ind]

theorem Simple.adj {I : Type} {A : Matrix I I ℝ} (h : Simple A) :
    (h.graph.adjMatrix ℤ).map (Int.castRingHom ℝ) = A := by
  ext i j
  simp only [SimpleGraph.adjMatrix_apply,Matrix.map_apply,Int.coe_castRingHom]
  split
  · rename_i e;exact Int.cast_one.trans (show A i j = 1 from e).symm
  · rename_i e;exact Int.cast_zero.trans ((h.binary i j).resolve_right e).symm

namespace Board
variable (T : Board B R K L D) (a : Fin B → L)

@[expose] def wire (j k : Fin B) : Node R → Node R → ℝ
  | .inl z, .inl t => road z t j k
  | .inl z, .inr (_,p) => delta j k * joiner z p
  | .inr (_,p), .inl z => delta j k * joiner z p
  | .inr (r,p), .inr (s,q) => T.cell a (j,r) (k,s) p q

@[expose] def net : Matrix (Site B R) (Site B R) ℝ := Matrix.of fun x y =>
  T.wire a x.1 y.1 x.2 y.2

theorem net_simple : Simple (T.net a) := by
  constructor
  · rintro ⟨j,z|⟨r,p⟩⟩ ⟨k,t|⟨s,q⟩⟩
    · exact road_binary _ _ _ _
    · exact (delta_binary j k).mul (joiner_binary z q)
    · exact (delta_binary j k).mul (joiner_binary t p)
    · exact T.cell_binary _ _ _ _ _
  · rintro ⟨j,z|⟨r,p⟩⟩
    · exact road_diag _ _
    · exact T.cell_diag _ _ _ _
  · rintro ⟨j,z|⟨r,p⟩⟩ ⟨k,t|⟨s,q⟩⟩
    · exact road_symm _ _ _ _
    · exact congrArg (· * joiner z q) (delta_symm j k)
    · exact congrArg (· * joiner t p) (delta_symm j k)
    · exact T.cell_symm _ _ _ _ _

@[expose] def contacts (i : K) : Set (Site B R) := {x | match x.2 with
  | .inl _ => False
  | .inr (r,p) => T.contact r = some (x.1,i) ∧ p = lead}

@[expose] def core : Marked (Site B R) K := ⟨(T.net_simple a).graph,T.contacts⟩

theorem core_adj : (T.core a).adj = T.net a := (T.net_simple a).adj

theorem core_disjoint : ∀ i j x, x ∈ (T.core a).sets i → x ∈ (T.core a).sets j → i = j := by
  rintro i j ⟨k,z|⟨r,p⟩⟩ h h'
  · exact False.elim h
  · change T.contact r = some (k,i) ∧ p = lead at h
    change T.contact r = some (k,j) ∧ p = lead at h'
    exact (Prod.mk.inj (Option.some.inj (h.1.symm.trans h'.1))).2

end Board

end Cells
end ConnectedDS
