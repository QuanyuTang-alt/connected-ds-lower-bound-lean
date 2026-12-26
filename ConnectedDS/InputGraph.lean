module

public import ConnectedDS.Centres
public import ConnectedDS.Padded
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Module
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Input
open Border Chance Krylov Walks
variable {I F : Type} [Field F] {r : ℕ}

abbrev Vertex (I : Type) (r : ℕ) := Site I r ⊕ (Fin r ⊕ Fin r)

@[expose] def core (i : I) : Vertex I r := .inl (.inl i)
@[expose] def ctr (j : Fin r) : Vertex I r := .inl (.inr j)
@[expose] def mid (j : Fin r) : Vertex I r := .inr (.inl j)
@[expose] def endpt (j : Fin r) : Vertex I r := .inr (.inr j)

@[expose] def X (G : SimpleGraph I) (σ : Toss I r) : Matrix (Vertex I r) (Vertex I r) ℤ :=
  grow ((active G σ).adjMatrix ℤ)
    (fromCols (fromRows 0 (1 : Matrix (Fin r) (Fin r) ℤ)) 0) (bip 1)

theorem X_graph (G : SimpleGraph I) (σ : Toss I r) : Adjacency (X G σ) := by
  apply (adjacency_graph (active G σ)).grow
  · exact adjacency_zero.grow adjacency_zero binary_one
  · exact (binary_zero.rows binary_one).cols binary_zero

theorem card_vertex [Fintype I] :
    Fintype.card (Vertex I r) = Fintype.card I + 3*r := by
  simp only [Vertex,Site,Fintype.card_sum,Fintype.card_fin]
  omega

variable [Fintype I] (G : SimpleGraph I) (σ : Toss I r) (x : Vertex I r → F)

theorem core_mul (i : I) :
    (Walks.liftM F (X G σ) *ᵥ x) (core i) =
      (Walks.liftM F (G.adjMatrix ℤ) *ᵥ (x ∘ core)) i +
      (∑ j, x (ctr j) • liftV F (cols ℤ (cables σ) j)) i := by
  rw [mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [X,core,ctr,Walks.liftM,grow,Matrix.map_apply,Int.coe_castRingHom,
    fromBlocks_apply₁₁,fromBlocks_apply₁₂,left_entry,top_entry]
  simp [core,Fintype.sum_sum_type,mulVec,dotProduct,Finset.sum_apply,liftV,mul_comm]

theorem ctr_mul (j : Fin r) :
    (Walks.liftM F (X G σ) *ᵥ x) (ctr j) =
      bits F (edge σ j) ⬝ᵥ (x ∘ Sum.inl) + x (mid j) := by
  rw [mulVec,dotProduct,Fintype.sum_sum_type]
  congr 1
  · apply sum_congr rfl
    intro i _
    change (((active G σ).adjMatrix ℤ (.inr j) i : ℤ) : F) * x (.inl i) = _
    rw [row_entry]
    simp [Chance.bits,digit]
  · simp [ctr,mid,X,grow,Walks.liftM,Fintype.sum_sum_type,Matrix.one_apply]

theorem mid_mul (j : Fin r) :
    (Walks.liftM F (X G σ) *ᵥ x) (mid j) = x (ctr j) + x (endpt j) := by
  simp [ctr,mid,endpt,X,grow,bip,Walks.liftM,Fintype.sum_sum_type,Matrix.one_apply,mulVec,dotProduct]

theorem endpt_mul (j : Fin r) :
    (Walks.liftM F (X G σ) *ᵥ x) (endpt j) = x (mid j) := by
  simp [endpt,mid,X,grow,bip,Walks.liftM,Fintype.sum_sum_type,Matrix.one_apply,mulVec,dotProduct]

end Input
end ConnectedDS
