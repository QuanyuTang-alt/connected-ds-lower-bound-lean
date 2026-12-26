module

public import ConnectedDS.BinaryWeights
public import ConnectedDS.IntegralSchur
public import ConnectedDS.Definitions
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

variable {I J K L : Type} {A : Matrix I I ℤ} {B : Matrix J J ℤ}

/-- Integer matrices used as adjacency matrices in explicit constructions. -/
structure Adjacency (A : Matrix I I ℤ) : Prop where
  bits : Binary A
  symm : Aᵀ = A
  diag : ∀ i, A i i = 0

@[expose] def Adjacency.graph (h : Adjacency A) : SimpleGraph I where
  Adj i j := A i j = 1
  symm := ⟨fun {i j} h' => (congrArg (fun M => M i j) h.symm).trans h'⟩
  loopless := ⟨fun i h' => zero_ne_one ((h.diag i).symm.trans h')⟩

theorem Adjacency.matrix (h : Adjacency A) : h.graph.adjMatrix ℤ = A := by
  ext i j
  rw [SimpleGraph.adjMatrix_apply]
  split <;> rename_i hj
  · exact Eq.symm hj
  · exact Eq.symm ((h.bits i j).resolve_right hj)

theorem adjacency_graph (G : SimpleGraph I) : Adjacency (G.adjMatrix ℤ) := by
  refine ⟨?_,by simp,by simp⟩
  intro i j
  rw [SimpleGraph.adjMatrix_apply]
  split <;> simp [Bit]

theorem adjacency_zero : Adjacency (0 : Matrix I I ℤ) :=
  ⟨binary_zero,rfl,fun _ => rfl⟩

theorem Binary.block {A : Matrix I K ℤ} {B : Matrix I L ℤ} {C : Matrix J K ℤ} {D : Matrix J L ℤ}
    (ha : Binary A) (hb : Binary B) (hc : Binary C) (hd : Binary D) :
    Binary (fromBlocks A B C D) := by
  rintro (i|i) (j|j)
  · exact ha i j
  · exact hb i j
  · exact hc i j
  · exact hd i j

theorem Binary.cols {A : Matrix I K ℤ} {B : Matrix I L ℤ} (ha : Binary A) (hb : Binary B) :
    Binary (fromCols A B) := by
  rintro i (j|j)
  · exact ha i j
  · exact hb i j

theorem Binary.rows {A : Matrix I K ℤ} {B : Matrix J K ℤ} (ha : Binary A) (hb : Binary B) :
    Binary (fromRows A B) := by
  rintro (i|i) j
  · exact ha i j
  · exact hb i j

theorem Adjacency.grow {Z : Matrix I J ℤ}
    (hA : Adjacency A) (hB : Adjacency B) (hz : Binary Z) :
    Adjacency (Border.grow A Z B) := by
  refine ⟨hA.bits.block hz hz.transpose hB.bits,?_,?_⟩
  · rw [Border.grow,fromBlocks_transpose,hA.symm,hB.symm,transpose_transpose]
  · rintro (i|i)
    · exact hA.diag i
    · exact hB.diag i

theorem Adjacency.reindex (h : Adjacency A) (e : J → I) :
    Adjacency (A.submatrix e e) :=
  ⟨fun i j => h.bits (e i) (e j), by rw [transpose_submatrix,h.symm], fun i => h.diag _⟩

end ConnectedDS
