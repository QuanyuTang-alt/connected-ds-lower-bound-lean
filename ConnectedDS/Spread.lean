module

public import ConnectedDS.PairLimit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Real
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Reader

set_option linter.unusedSectionVars false

variable {V J I : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  [Fintype I] [DecidableEq I]

variable {P ε δ Z x : ℝ} {k : ℕ}

variable {F : Matrix V J ℝ} {M : Matrix V V ℝ} {U H : Type}
  [Fintype U] [Fintype H] [DecidableEq H]

structure Spread (M : Matrix V V ℝ) (F : Matrix V J ℝ) (P ε δ : ℝ) : Prop where
  low : ∀ i, 1-ε ≤ P * gram F i i
  edge : ∀ i j, P * gram F i i ≤ 1+δ → P * gram F j j ≤ 1+δ →
    M i j ≤ P * gram F i j + 1/3

theorem force_clusters (a : Binary M) (h : Support M F Z) (t : Tolerance P ε δ Z (Fintype.card H))
    (d : Spread M F P ε δ) (hr : Fintype.card J = Fintype.card U + Fintype.card H)
    (hn : (Fintype.card U : ℝ) + Fintype.card H * P ≤ Fintype.card V) :
    Nonempty (Clusters M F Z U H) := by
  have hp : 0 < P := by linarith [t.large]
  have hx (i : V) : 0 < gram F i i :=
    pos_of_mul_pos_right (by linarith [t.small,d.low i] : 0 < P * gram F i i) hp.le
  have hs : (Fintype.card H:ℝ) * (P-1) ≤ ∑ i, (1-gram F i i) := by
    rw [sum_sub_distrib,total h.orth,hr,Nat.cast_add]
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one]
    linarith
  have hw := t.trace_low (fun i => gram F i i) d.low (gram_upper h.orth) hs (h.entropy hx)
  obtain ⟨b,hb,hpos,s,hsub,hin,hc⟩ := choose_rows h.orth hw
  have hy (i : V) (hi : i ∈ s) : P * gram F i i ≤ 1+δ := (mem_filter.mp (hin hi)).2
  have he : Z * minor (gram F) s < 2 := by
    have hl : minor (gram F) s ≤ ((1+δ)/P)^(Fintype.card H) := by
      apply (minor_le (gram_psd F) s).trans
      rw [← hc,← prod_const]
      exact prod_le_prod₀ (fun i _ => (hx i).le)
        (fun i hi => (le_div_iff₀ hp).mpr (by rw [mul_comm];exact hy i hi))
    exact (mul_le_mul_of_nonneg_left hl h.pos.le).trans_lt (t.narrow.trans_lt (by norm_num))
  have u := h.sole hsub hb hpos he
  apply clusters h a u _ hc hr
  ext i j
  rw [part,submatrix_apply,Matrix.one_apply]
  split_ifs with hij
  · subst j
    exact a.diag _
  have hn' : i.val ≠ j.val := mt Subtype.ext hij
  have hb' := u.pair t h.pos hc hy i.property j.property hn'
  have hl := d.edge i j (hy _ i.property) (hy _ j.property)
  exact (a.bit _ _).resolve_right (by linarith)

end Reader
end ConnectedDS
