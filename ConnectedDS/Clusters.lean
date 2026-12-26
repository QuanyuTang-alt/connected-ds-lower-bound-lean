module

public import ConnectedDS.CopyFibres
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

variable {F : Matrix V J ℝ} {M : Matrix V V ℝ} {Z : ℝ}

variable {s b : Finset V} {U H : Type} [Fintype U] [Fintype H] [DecidableEq U] [DecidableEq H]

abbrev Cloud {H : Type} (p : H → ℕ) := Σ i : H, Fin (p i)
abbrev Space (U : Type) {H : Type} (p : H → ℕ) := U ⊕ Cloud p

theorem space_card (U : Type) [Fintype U] (p : H → ℕ) :
    Fintype.card (Space U p) = Fintype.card U + ∑ i, p i := by
  simp [Space,Cloud,Fintype.card_sigma]

namespace Copies
variable (C : Copies M s b)

@[expose] def arrange (hs : s ⊆ b) (e : H ≃ ↥s) (f : U ≃ ↥(b \ s)) :
    Space U (C.size hs e) ≃ V :=
  Equiv.ofBijective (Sum.elim (fun i => (f i).val) (fun v => C.point hs e v.1 v.2)) (by
    have hx (i : U) : (C.dst (f i).val).val ∉ s := by
      obtain ⟨hb,hn⟩ := mem_sdiff.mp (f i).property
      have ht := C.fixes ⟨(f i).val,hb⟩
      exact (congrArg Subtype.val ht).symm ▸ hn
    have hn (i : U) (v : Cloud (C.size hs e)) : (f i).val ≠ C.point hs e v.1 v.2 := by
      intro he
      have h := hx i
      rw [he,C.dest] at h
      exact h (e v.1).property
    constructor
    · rintro (i|v) (j|w) he
      · exact congrArg Sum.inl (f.injective (Subtype.ext he))
      · exact (hn i w he).elim
      · exact (hn j v he.symm).elim
      · exact congrArg Sum.inr (C.inj hs e he)
    · intro i
      by_cases hi : (C.dst i).val ∈ s
      · obtain ⟨j,k,hk⟩ := C.has hs e i hi
        exact ⟨.inr ⟨j,k⟩,hk⟩
      obtain ⟨u,hu⟩ := f.surjective ⟨_,mem_sdiff.mpr ⟨(C.dst i).property,hi⟩⟩
      exact ⟨.inl u,(congrArg Subtype.val hu).trans (C.outside i hi)⟩)
end Copies

@[expose] def plug (p : H → ℕ) (B : Matrix U U ℝ) (A : Matrix U H ℝ) :
    Matrix (Space U p) (Space U p) ℝ :=
  Matrix.fromBlocks B (A.submatrix id Sigma.fst) (Aᵀ.submatrix Sigma.fst id)
    ((1 : Matrix H H ℝ).submatrix Sigma.fst Sigma.fst)

structure Clusters (M : Matrix V V ℝ) (F : Matrix V J ℝ) (Z : ℝ) (U H : Type)
    [Fintype H] [DecidableEq H] where
  p : H → ℕ
  pos : ∀ i, 0 < p i
  prod : ∏ i, (p i : ℝ) = Z
  e : Space U p ≃ V
  B : Matrix U U ℝ
  A : Matrix U H ℝ
  binary : Binary B
  bits : ∀ u i, A u i = 0 ∨ A u i = 1
  form : M.submatrix e e = plug p B A
  projection : ∀ i j, (p i : ℝ) * gram F (e (.inr ⟨i,j⟩)) (e (.inr ⟨i,j⟩)) = 1

theorem clusters (h : Support M F Z) (a : Binary M)
    (u : Sole F Z s b) (he : part M s = 1)
    (hh : s.card = Fintype.card H) (hr : Fintype.card J = Fintype.card U + Fintype.card H) :
    Nonempty (Clusters M F Z U H) := by
  obtain ⟨C⟩ := u.copies h a he
  let e : H ≃ ↥s := Fintype.equivOfCardEq (by simp [hh])
  let f : U ≃ ↥(b \ s) := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe,card_sdiff_of_subset u.sub,hh,u.size,hr,Nat.add_sub_cancel])
  let B : Matrix U U ℝ := M.submatrix (fun j => (f j).val) (fun j => (f j).val)
  let A : Matrix U H ℝ := M.submatrix (fun j => (f j).val) (fun j => (e j).val)
  refine ⟨⟨C.size u.sub e,fun i => C.mult_pos _, C.prod_inside h u e, C.arrange u.sub e f,
    B,A,⟨fun _ => a.diag _, fun _ _ => a.symm _ _, fun _ _ => a.bit _ _⟩,
    fun _ _ => a.bit _ _,?_,?_⟩⟩
  · ext (v|⟨i,j⟩) (w|⟨k,l⟩)
    · rfl
    · change M (f v).val (C.point u.sub e k l) = M (f v).val (e k).val
      rw [a.symm, C.within, a.symm]
    · change M (C.point u.sub e i j) (f w).val = M (f w).val (e i).val
      rw [C.within,a.symm]
    · change M (C.point u.sub e i j) (C.point u.sub e k l) = (1 : Matrix H H ℝ) i k
      rw [C.within,a.symm,C.within,a.symm]
      have hv := congrArg (fun N : Matrix s s ℝ => N (e i) (e k)) he
      simpa only [part,submatrix_apply,Matrix.one_apply,e.injective.eq_iff] using hv
  · intro i j
    change _ * gram F (C.point u.sub e i j) (C.point u.sub e i j) = _
    have hd := C.diagonal_size h u (Copies.index u.sub (e i))
    change (C.size u.sub e i : ℝ) * gram F (e i).val (e i).val = _ at hd
    simp only [gram,Matrix.mul_apply,transpose_apply,h.frame_of_rows (C.within u.sub e i j)] at hd ⊢
    exact hd

end Reader
end ConnectedDS
