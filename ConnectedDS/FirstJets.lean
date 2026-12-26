module

public import ConnectedDS.MatchingNormal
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

theorem vec_card (A : Set V) : vec A ⬝ᵥ vec A = (Fintype.card A : ℤ) := by
  rw [Fintype.card_subtype,← sum_boole]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ A <;> simp [vec,hi]

theorem vec_disjoint : vec A ⬝ᵥ vec B = 0 ↔ Disjoint A B := by
  rw [dotProduct,Set.disjoint_left]
  constructor
  · intro h i hi hj
    have h1 : ∀ j ∈ (univ : Finset V), 0 ≤ vec A j * vec B j := by
      intro j _;unfold vec;split_ifs <;> norm_num
    have he := (sum_eq_zero_iff_of_nonneg h1).mp h i (mem_univ _)
    simp [vec,hi,hj] at he
  · intro h
    apply sum_eq_zero
    intro i _
    by_cases hi : i ∈ A
    · simp [vec,h hi,hi]
    · simp [vec,hi]

variable {W K : Type} [Fintype W] {P : Marked V K} {Q : Marked W K}

@[expose] def EqualMoments (P : Marked V K) (Q : Marked W K) (d : ℕ) :=
  ∀ t ≤ d, ∀ i j, moment (P.graph.adjMatrix ℤ) (marks P.sets) t i j =
    moment (Q.graph.adjMatrix ℤ) (marks Q.sets) t i j

@[expose] def col (P : Marked V K) (i : K) := vec (P.sets i)
@[expose] def nextCol (P : Marked V K) (i : K) := P.graph.adjMatrix ℤ *ᵥ col P i

theorem EqualMoments.zero (h : EqualMoments P Q 2) (i j : K) :
    col P i ⬝ᵥ col P j = col Q i ⬝ᵥ col Q j := by
  have he := h 0 (by decide) i j
  simp only [moment,walk,pow_zero,one_mulVec] at he
  exact he

theorem EqualMoments.card (h : EqualMoments P Q 2) (i : K) :
    Fintype.card (P.sets i) = Fintype.card (Q.sets i) := by
  have hh := h.zero i i
  rw [col,col,vec_card,vec_card] at hh
  exact_mod_cast hh

theorem EqualMoments.disjoint (h : EqualMoments P Q 2) {i j : K}
    (hij : Disjoint (P.sets i) (P.sets j)) : Disjoint (Q.sets i) (Q.sets j) :=
  vec_disjoint.mp ((h.zero i j).symm.trans (vec_disjoint.mpr hij))

theorem EqualMoments.one (h : EqualMoments P Q 2) (i j : K) :
    col P i ⬝ᵥ nextCol P j = col Q i ⬝ᵥ nextCol Q j := by
  have he := h 1 (by decide) i j
  simp only [moment,walk,pow_one] at he
  exact he

theorem EqualMoments.one' (h : EqualMoments P Q 2) (i j : K) :
    nextCol P i ⬝ᵥ col P j = nextCol Q i ⬝ᵥ col Q j := by
  rw [dotProduct_comm,h.one,dotProduct_comm]

theorem EqualMoments.two (h : EqualMoments P Q 2) (i j : K) :
    nextCol P i ⬝ᵥ nextCol P j = nextCol Q i ⬝ᵥ nextCol Q j := by
  have he := ((walk_pairing (adjacency_graph P.graph).symm (marks P.sets) (1,i) (1,j)).trans
    (h 2 le_rfl i j)).trans
      (walk_pairing (adjacency_graph Q.graph).symm (marks Q.sets) (1,i) (1,j)).symm
  simp only [walk,pow_one] at he
  exact he

theorem EqualMoments.image (h : EqualMoments P Q 2) {i j : K}
    (hh : nextCol P i = col P j) : nextCol Q i = col Q j := by
  rw [← sub_eq_zero,← dotProduct_self_eq_zero]
  simp only [sub_dotProduct,dotProduct_sub,← h.two,← h.one',← h.one,← h.zero,hh,sub_self]

theorem EqualMoments.add (h : EqualMoments P Q 2) {i j k : K}
    (hh : nextCol P i = col P j + col P k) : nextCol Q i = col Q j + col Q k := by
  rw [← sub_eq_zero,← dotProduct_self_eq_zero]
  simp only [sub_dotProduct,dotProduct_sub,add_dotProduct,dotProduct_add,
    ← h.two,← h.one',← h.one,← h.zero,hh]
  ring

end Input
end ConnectedDS
