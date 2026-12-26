module

public import ConnectedDS.CoreAlignment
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
variable {B d : ℕ} {R K L D X W : Type}
  {T : Board B R K L D} {a : Fin B → L} {P : Marked X K}
  {Q : Marked W (K ⊕ Code R D d)}
  [Fintype X] [Fintype W] [Fintype R]

namespace Comparison
variable (M : Comparison T a P d Q)

theorem back_columns {e : X ⊕ Site B R ≃ W} (he : ∀ x, e (.inr x) = M.place x)
    (c : K ⊕ Code R D d) (v : X ⊕ Site B R) :
    Q.cols.col c (e v) = (T.model M.guess (leftover Q e) d).cols.col c v := by
  rcases c with k|c
  · rw [Board.model,glue_col_l]
    rcases v with x|x
    · rw [left_l,col_eq,col_eq];rfl
    · rw [he,left_r,M.empty_ext (M.loc x).has]
  · rw [T.model_col,← M.mark]
    rcases v with x|x
    · rw [right_l,M.observed_out (M.obs c) (M.outside_left he x)]
    · rw [he,M.read_all,right_r]

end Comparison

theorem same_of_tables {I J U : Type} {P : Marked I U} {Q : Marked J U} (e : I ≃ J)
    (ha : ∀ v w, Q.adj (e v) (e w) = P.adj v w)
    (hc : ∀ i v, Q.cols.col i (e v) = P.cols.col i v) :
    P.Same Q := by
  have he (v w : I) : Q.graph.Adj (e v) (e w) ↔ P.graph.Adj v w := by
    have hh := ha v w
    rw [adj_eq,adj_eq] at hh
    by_cases h : P.graph.Adj v w <;> by_cases g : Q.graph.Adj (e v) (e w) <;> simp [h,g] at hh ⊢
  refine ⟨{ toEquiv := e, map_rel_iff' := he _ _ },fun i v => ?_⟩
  change v ∈ P.sets i ↔ e v ∈ Q.sets i
  have hh := hc i v
  rw [col_eq,col_eq] at hh
  by_cases h : v ∈ P.sets i <;> by_cases g : e v ∈ Q.sets i <;> simp [h,g] at hh ⊢

theorem base_recognition [Fintype K] [Fintype D]
    (hb : B < 2 ^ d) (hc : Fintype.card (X ⊕ Site B R) = Fintype.card W)
    (h : Input.EqualMoments (T.model a P d) Q 2) :
    ∃ b : Fin B → L, ∃ P' : Marked X K, (T.model b P' d).Same Q := by
  obtain ⟨u⟩ := transport_exists hc h
  let M : Comparison T a P d Q := ⟨u,hb⟩
  obtain ⟨e,he⟩ := Input.extend_slot (I := X) M.place M.place_inj
    (hc.symm.trans Fintype.card_sum)
  exact ⟨M.guess,Comparison.leftover Q e,same_of_tables e (M.back_matrix he) (M.back_columns he)⟩

end Cells
end ConnectedDS
