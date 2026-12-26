module

public import ConnectedDS.NestedDet
public import ConnectedDS.CompactSigns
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

theorem expand (P : Marked V K) (hp : ∀ i, 2 < p i) :
    whole P p = Compact.extend (Core V K) p * shrink P p * (Compact.extend (Core V K) p)ᵀ :=
  Compact.representation (fun i => by have := hp i;omega) _ _

theorem shrink_volume (h : Border.Units (P.graph.adjMatrix ℤ)) (hp : ∀ i, 2 < p i) :
    |(shrink P p).det| = volume p := by
  have ht := unit_coeff.mp h (-1) (by norm_num)
  push_cast at ht
  have hs := congrArg abs (shrink_det P (-1) (by norm_num) hp)
  rw [abs_mul,ht,one_mul,neg_add_cancel,zero_smul,zero_sub,det_neg,abs_mul,abs_pow,
    abs_neg,abs_one,one_pow,one_mul] at hs
  simpa [volume,Finset.abs_prod] using hs

theorem volume_pos (hp : ∀ i, 2 < p i) : 0 < volume p := by
  refine prod_pos (fun i _ => ?_)
  exact_mod_cast show 0 < p i from lt_trans (by decide) (hp i)

theorem support (h : Border.Units (P.graph.adjMatrix ℤ)) (hp : ∀ i, 2 < p i) :
    Support (whole P p) (Compact.extend (Core V K) p) (volume p) := by
  exact ⟨Compact.orth _ (fun i => by have := hp i;omega),
    ⟨_,expand P hp,shrink_volume h hp⟩,volume_pos hp,(whole_binary P p).integer⟩

theorem transfer_units {Q : Marked V K}
    (h : Border.Units (P.graph.adjMatrix ℤ)) (hp : ∀ i, 2 < p i)
    (S : Switch (whole P p) (whole Q p)) : Border.Units (Q.graph.adjMatrix ℤ) := by
  have hd : (shrink P p).det ≠ 0 :=
    abs_pos.mp (by rw [shrink_volume h hp];exact volume_pos hp)
  apply unit_coeff.mpr
  intro t ht
  have ht' : (t:ℝ)*(t:ℝ) = 1 := by exact_mod_cast ht
  have hh := Compact.transport_det S (expand P hp) (expand Q hp)
    (Compact.orth _ (fun i => by have := hp i;omega)) hd ((t:ℝ)+1)
  rw [shrink_det P _ ht' hp,shrink_det Q _ ht' hp] at hh
  have hn : (∏ i, ((t:ℝ)+1-p i)) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i _
    have hi : 2 < (p i:ℝ) := by exact_mod_cast hp i
    exact sub_ne_zero.mpr (ne_of_lt (by nlinarith))
  rw [← mul_right_cancel₀ hn hh]
  exact unit_coeff.mp h _ ht

end Arms

end Reader
end ConnectedDS
