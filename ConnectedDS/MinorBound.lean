module

public import ConnectedDS.MinorSum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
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

set_option linter.unusedSectionVars false

variable {V J I : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  [Fintype I] [DecidableEq I]

variable {M : Matrix V V ℝ} {s : Finset V} {i : V}

theorem minor_ge (h : M.PosSemidef) (s : Finset V) : 0 ≤ minor M s :=
  (h.submatrix (Subtype.val : s → V)).det_nonneg

theorem minor_insert_eq (M : Matrix V V ℝ) (hi : i ∉ s) :
    minor M (insert i s) =
      det (Matrix.fromBlocks (part M s) (of fun j (_ : Unit) => M j.val i)
        (of fun (_ : Unit) j => M i j.val) (of fun _ _ => M i i)) := by
  let f : ↥s ⊕ Unit → ↥(insert i s) :=
    Sum.elim (fun j => ⟨j.val,mem_insert_of_mem j.property⟩) (fun _ => ⟨i,mem_insert_self ..⟩)
  have hf : Function.Injective f := by
    rintro (j|u) (k|v) h
    · exact congrArg Sum.inl (Subtype.ext (congrArg (Subtype.val : ↥(insert i s) → V) h))
    · have e : j.val = i := congrArg Subtype.val h
      exact (hi (e ▸ j.property)).elim
    · have e : k.val = i := congrArg Subtype.val h.symm
      exact (hi (e ▸ k.property)).elim
    · exact congrArg Sum.inr (Subsingleton.elim _ _)
  let e := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,by rw [Fintype.card_coe,card_insert_of_notMem hi];simp⟩)
  rw [minor, ← det_submatrix_equiv_self e]
  congr 1
  ext (j|u) (k|v) <;> rfl

theorem minor_insert_le (h : M.PosSemidef) (hi : i ∉ s) :
    minor M (insert i s) ≤ M i i * minor M s := by
  by_cases he : minor M (insert i s) = 0
  · rw [he]; exact mul_nonneg h.diag_nonneg (minor_ge h s)
  have hp : (part M (insert i s)).PosDef :=
    (h.submatrix _).posDef_iff_det_ne_zero.mpr he
  have hp' : (part M s).PosDef :=
    hp.submatrix (e := fun j : s => ⟨j.val,mem_insert_of_mem j.property⟩)
      (fun _ _ he => Subtype.ext (congrArg (Subtype.val : ↥(insert i s) → V) he))
  let _ := hp'.isUnit.invertible
  let B : Matrix Unit s ℝ := of fun _ j => M i j.val
  have hb : (of fun j (_ : Unit) => M (j : s).val i) = Bᴴ := by
    ext j u
    simpa [B,eq_comm] using h.1.apply i j.val
  rw [minor_insert_eq M hi,hb,det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv,det_unique (n := Unit),
    Matrix.sub_apply, of_apply, mul_comm (M i i)]
  exact mul_le_mul_of_nonneg_left (sub_le_self _
    (hp'.posSemidef.inv.mul_mul_conjTranspose_same B).diag_nonneg) hp'.det_pos.le

theorem minor_mul_bound (h : M.PosSemidef) (s t : Finset V) (hd : Disjoint s t) :
    minor M (s ∪ t) ≤ (∏ i ∈ s, M i i) * minor M t := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [disjoint_insert_left] at hd
    rw [insert_union,prod_insert hi,mul_assoc]
    exact (minor_insert_le h (show i ∉ s ∪ t by simp [hi,hd.1])).trans
      (mul_le_mul_of_nonneg_left (ih hd.2) h.diag_nonneg)

@[simp] theorem minor_empty (M : Matrix V V ℝ) : minor M ∅ = 1 := det_isEmpty

theorem minor_le (h : M.PosSemidef) (s : Finset V) :
    minor M s ≤ ∏ i ∈ s, M i i := by
  simpa using minor_mul_bound h s ∅ (disjoint_empty_right _)

@[simp] theorem minor_single (M : Matrix V V ℝ) (i : V) : minor M {i} = M i i := by
  let e : Unit ≃ ↥({i} : Finset V) :=
    ⟨fun _ => ⟨i,mem_singleton_self i⟩, fun _ => (),fun _ => rfl,
     fun j => Subtype.ext (mem_singleton.mp j.property).symm⟩
  rw [minor,← det_submatrix_equiv_self e,det_unique]
  rfl

theorem minor_pair (M : Matrix V V ℝ) {j : V} (h : i ≠ j) :
    minor M {i,j} = M i i * M j j - M i j * M j i := by
  let e : Fin 2 ≃ ↥({i,j} : Finset V) :=
    ⟨fun k => if k = 0 then ⟨i,by simp⟩ else ⟨j,by simp⟩,fun a => if a.val = i then 0 else 1,
     by intro k;fin_cases k <;> simp [Ne.symm h],
     by
       intro a
       apply Subtype.ext
       have ha : a.val = i ∨ a.val = j := (mem_insert.mp a.property).imp_right mem_singleton.mp
       rcases ha with he | he
       · simp [he]
       · simp [he,Ne.symm h]⟩
  rw [minor,← det_submatrix_equiv_self e,det_fin_two]
  rfl

end Reader
end ConnectedDS
