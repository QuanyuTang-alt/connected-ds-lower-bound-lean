module

public import ConnectedDS.WalkTest
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Polynomial Module
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Walks
variable {I F : Type} [Fintype I] [Field F] {A : Matrix I I ℤ} {S T : Finset (I → ℤ)} {t : F}

@[expose] def invisible (A : Matrix I I ℤ) (t : F) (S : Finset (I → ℤ)) :
    Submodule F (I → F) where
  carrier := {x | liftM F A *ᵥ x = t • x ∧ ∀ u ∈ S, liftV F u ⬝ᵥ x = 0}
  zero_mem' := ⟨by simp,fun _ _ => by simp⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨by rw [mulVec_add,hx.1,hy.1,smul_add],fun u hu => by
      rw [dotProduct_add,hx.2 u hu,hy.2 u hu,add_zero]⟩
  smul_mem' := by
    intro c x hx
    exact ⟨by rw [mulVec_smul,hx.1,smul_comm],fun u hu => by
      rw [dotProduct_smul,hx.2 u hu,smul_zero]⟩

@[expose] def left (A : Matrix I I ℤ) (t : F) (S : Finset (I → ℤ)) :=
  finrank F (invisible A t S)

theorem left_mono (A : Matrix I I ℤ) (t : F) (h : S ⊆ T) : left A t T ≤ left A t S :=
  Submodule.finrank_mono (show invisible A t T ≤ invisible A t S from
    fun _ hx => ⟨hx.1,fun u hu => hx.2 u (h hu)⟩)

theorem left_zero : left A t S = 0 ↔ ∀ x ∈ invisible A t S, x = 0 := by
  rw [left,Submodule.finrank_eq_zero]
  exact ⟨fun h x hx => by rw [h] at hx; exact hx,fun h => eq_bot_iff.mpr (fun _ hx => h _ hx)⟩

theorem left_pos : 0 < left A t S ↔ ∃ x ∈ invisible A t S, x ≠ 0 := by
  rw [Nat.pos_iff_ne_zero,Ne,left_zero]
  push Not
  rfl

theorem drop {u : I → ℤ} {x : I → F} (hx : x ∈ invisible A t S)
    (hu : liftV F u ⬝ᵥ x ≠ 0) : left A t (insert u S) < left A t S := by
  have hh : invisible A t (insert u S) ≤ invisible A t S :=
    fun _ hv => ⟨hv.1,fun y hy => hv.2 y (mem_insert_of_mem hy)⟩
  by_contra! he
  have e := Submodule.eq_of_le_of_finrank_le hh he
  rw [← e] at hx
  exact hu (hx.2 _ (mem_insert_self _ _))

theorem detects_iff :
    Detects F A (Subtype.val : ↥S → I → ℤ) ↔ ∀ t : F, left A t S = 0 := by
  exact ⟨fun h t => left_zero.mpr fun x hx => h t x hx.1 (fun u => hx.2 _ u.2),
    fun h t x hx hu => left_zero.mp (h t) x ⟨hx,fun u hm => hu ⟨u,hm⟩⟩⟩

variable [DecidableEq I]

@[expose] def pencil (A : Matrix I I ℤ) (t : F) : Matrix I I F :=
  t • (1 : Matrix I I F) - liftM F A

theorem pencil_ker (x : I → F) :
    pencil A t *ᵥ x = 0 ↔ liftM F A *ᵥ x = t • x := by
  rw [pencil,sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero,eq_comm]

theorem left_empty : left A t ∅ = nullity (pencil A t) := by
  have hh : invisible A t ∅ = LinearMap.ker (pencil A t).mulVecLin := by
    ext x
    rw [LinearMap.mem_ker,mulVecLin_apply,pencil_ker]
    exact ⟨fun h => h.1,fun h => ⟨h,by simp⟩⟩
  rw [left,hh,nullity]

@[expose] def roots (F : Type) [Field F] (A : Matrix I I ℤ) :=
  (liftM F A).charpoly.roots.toFinset

theorem roots_card : (roots F A).card ≤ Fintype.card I := by
  simpa only [roots,Matrix.charpoly_natDegree_eq_dim] using
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (liftM F A).charpoly)

theorem in_roots (h : 0 < left A t S) : t ∈ roots F A := by
  have hh := h.trans_le (left_mono A t (empty_subset _))
  rw [left_empty] at hh
  rw [roots,Multiset.mem_toFinset,Polynomial.mem_roots
    (Matrix.charpoly_monic _).ne_zero,Polynomial.IsRoot,Matrix.eval_charpoly]
  have he : Matrix.scalar I t = t • (1 : Matrix I I F) := by
    ext i j
    simp [Matrix.scalar_apply,Matrix.one_apply,Matrix.diagonal_apply]
  rw [he]
  exact Classical.byContradiction fun hn => hh.ne' (null_det.mpr hn)

end Walks
end ConnectedDS
