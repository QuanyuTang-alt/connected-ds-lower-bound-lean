module

public import ConnectedDS.BulkBase
public import ConnectedDS.Instrument
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Reader

namespace Arms

set_option linter.unusedSectionVars false

open Border

variable {V W U K : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K]

variable {L H : Type} [Fintype L] [DecidableEq L] [Fintype H] [DecidableEq H]
  {p : L × K → ℕ} {n τ d : ℝ} {P : Marked V K}

set_option synthInstance.maxSize 4096

variable {m a x : ℝ}

theorem bulk_base (h : Bulk (graphM P.graph) m a) (hx : High x)
    (hc : (Fintype.card (Core V K):ℝ) ≤ x^2001) (hk : (Fintype.card K:ℝ) ≤ x) :
    Bulk (base P) m (a+3*x^1010+3*x^1010) := by
  have ht : (Fintype.card (Tips K):ℝ) ≤ x^8 := by
    simp [Tips,Triple]
    linarith only [hk,hx.le ((hx.c 5).mul hx.self) (hx.dn 8)]
  have hw : (Fintype.card (Wing V K):ℝ) ≤ x^2001 := by
    rw [show Fintype.card (Core V K) = Fintype.card (Wing V K) + Fintype.card K
        from Fintype.card_sum,Nat.cast_add] at hc
    exact le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) hc
  let A := (base P).submatrix (Sum.inl : Wing V K → Core V K) Sum.inl
  have he : A.submatrix Sum.inl Sum.inl = graphM P.graph := by
    ext i j
    simp [A,base,baseMat,core,arm,grow,graphM,raise_apply]
  exact (h.extend_short he ((base_binary P).pull Sum.inl) hx hw ht).extend_short
    rfl (base_binary P) hx hc (hk.trans (hx.le hx.self (hx.dn 8)))

theorem base_estimate (hx : High x) (hl : x^2000 ≤ n) (hu : n ≤ x^2001)
    (hc : (Fintype.card (Core V K):ℝ) ≤ n) (hk : (Fintype.card K:ℝ) ≤ x)
    (hm : n-m ≤ n/100000) (hd : d ≤ x^1006)
    (h : Bulk (graphM P.graph) m (2*d+3+3*x^1010+3*x^1010)) :
    Base (base P) n (x^1030) := by
  refine (bulk_base h hx (hc.trans hu) hk).base (base_binary P) hc
    ((hx.dn 2000).ge.trans_le hl) (hx.dn 1030).ge ?_ ?_ hm
  · have i := hd.trans (hx.le (hx.up 1006) (hx.dn 1010))
    linarith only [i,hx.le (hx.c 3) (hx.dn 1010),
      hx.le ((hx.c 30).mul (hx.up 1010)) (hx.dn 1030)]
  exact (hx.le (hx.up 1030) ((hx.dn 2000).div (hx.c 100000))).trans
    (div_le_div_of_nonneg_right hl (by norm_num))

end Arms

end Reader
end ConnectedDS
