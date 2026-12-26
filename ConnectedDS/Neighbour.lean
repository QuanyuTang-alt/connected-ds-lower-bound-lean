module

public import ConnectedDS.BodyDet
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Input
variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {A B C : Set V} {r n b : ℕ}

@[expose] def vec (A : Set V) (v : V) : ℤ := if v ∈ A then 1 else 0

@[expose] def neighbours (G : SimpleGraph V) (A : Set V) (i : V) :=
  univ.filter fun j => j ∈ A ∧ G.Adj i j

theorem count_neighbours (G : SimpleGraph V) (A : Set V) (i : V) :
    (G.adjMatrix ℤ *ᵥ vec A) i = (neighbours G A i).card := by
  rw [neighbours,← sum_boole]
  apply sum_congr rfl
  intro j _
  simp only [SimpleGraph.adjMatrix_apply,vec]
  by_cases h : j ∈ A <;> by_cases h' : G.Adj i j <;> simp [h,h']

theorem no_neighbour {i : V} (h : (G.adjMatrix ℤ *ᵥ vec A) i = 0)
    (j : V) (hj : j ∈ A) : ¬ G.Adj i j := by
  rw [count_neighbours,Int.natCast_eq_zero,card_eq_zero] at h
  intro ha
  have hm : j ∈ neighbours G A i := mem_filter.mpr ⟨mem_univ _,hj,ha⟩
  rw [h] at hm
  exact notMem_empty _ hm

theorem one_neighbour {i : V} (h : (G.adjMatrix ℤ *ᵥ vec A) i = 1) :
    ∃ j : A, ∀ k : A, G.Adj i k ↔ k = j := by
  rw [count_neighbours] at h
  have h : (neighbours G A i).card = 1 := by omega
  rw [card_eq_one] at h
  obtain ⟨j,hj⟩ := h
  have he (k : V) : k ∈ A ∧ G.Adj i k ↔ k = j := by
    rw [← mem_singleton,← hj]
    simp only [neighbours,mem_filter,mem_univ,true_and]
  exact ⟨⟨j,((he j).mpr rfl).1⟩,fun k => (and_iff_right k.property).symm.trans
    ((he k).trans ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩)⟩

variable [DecidableEq V]

theorem another (hu : Border.Units (G.adjMatrix ℤ)) {i j : V} (he : G.Adj i j)
    (ha : ∀ k, G.Adj i k → k = j) : ∃ k, G.Adj j k ∧ k ≠ i := by
  by_contra! hb
  have hh : Border.signed 1 (G.adjMatrix ℤ) i = Border.signed 1 (G.adjMatrix ℤ) j := by
    funext k
    have h1 : G.Adj i k ↔ k = j := ⟨ha k,fun h => h.symm ▸ he⟩
    have h2 : G.Adj j k ↔ k = i := ⟨hb k,fun h => h.symm ▸ he.symm⟩
    simp only [Border.signed,one_smul,Matrix.add_apply,Matrix.one_apply,
      SimpleGraph.adjMatrix_apply,h1,h2]
    simp only [eq_comm,add_comm]
  have hz := hu 1 (by decide)
  rw [det_zero_of_row_eq he.ne hh,abs_zero] at hz
  contradiction

structure Matching (G : SimpleGraph V) (A B C : Set V) (r : ℕ) : Prop where
  ab : Disjoint A B
  ac : Disjoint A C
  bc : Disjoint B C
  a : Fintype.card A = r
  b : Fintype.card B = r
  c : Fintype.card C = r
  first : G.adjMatrix ℤ *ᵥ vec A = vec B
  second : G.adjMatrix ℤ *ᵥ vec B = vec A + vec C

end Input
end ConnectedDS
