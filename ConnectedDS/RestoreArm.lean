module

public import ConnectedDS.ArmTags
public import ConnectedDS.Placement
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

variable {A B : Matrix V V ℤ} {Z Y : Matrix V K ℤ}

theorem perm_pow {R : Type} [CommRing R] (M : Matrix V V R) (e : W ≃ V) (k : ℕ) :
    M.submatrix e e ^ k = (M ^ k).submatrix e e := by
  induction k with
  | zero => rw [pow_zero,pow_zero,submatrix_one_equiv]
  | succ k ih => rw [pow_succ,pow_succ,ih,← submatrix_mul _ _ e e e e.bijective]

theorem perm_tag (A : Matrix V V ℤ) (Z : Matrix V K ℤ) (e : W ≃ V) (k : ℕ) :
    tagPow (A.submatrix e e) (Z.submatrix e id) k = tagPow A Z k := by
  rw [tagPow,perm_pow,transpose_submatrix,← submatrix_mul _ _ id e e e.bijective,
    ← submatrix_mul _ _ id e id e.bijective,submatrix_id_id]
  rfl

theorem restore_arm {M : Matrix (Wing V K) (Wing V K) ℤ} {Y : Matrix (Wing V K) K ℤ}
    (ha : Adjacency A) (hz : ConnectedDS.Binary Z)
    (hm : Adjacency M) (hy : ConnectedDS.Binary Y)
    (h : ∀ k, k ≤ 8 → tagPow (arm A Z) (start V K) k = tagPow M Y k) :
    ∃ (B : Matrix V V ℤ) (L : Matrix V K ℤ), Adjacency B ∧ ConnectedDS.Binary L ∧
      (∀ k, k ≤ 2 → tagPow A Z k = tagPow B L k) ∧
      ∃ e : Wing V K ≃ Wing V K, M.submatrix e e = arm B L ∧ Y.submatrix e id = start V K := by
  have hj := (arm_good_jets A Z).transfer (arm_good A Z ha hz).symm hm.symm h
  let f : Branches M Y := fun i => (hj.branch hm hy i).some
  obtain ⟨e,he⟩ := place (W := V) f hj rfl
  let B := M.submatrix (outer e) (outer e)
  let L := M.submatrix (outer e) (entry e)
  have hb : Adjacency B := hm.reindex _
  have hl : ConnectedDS.Binary L := fun _ _ => hm.bits _ _
  have h1 := he.restore hm hj
  have h2 := he.start_eq
  refine ⟨B,L,hb,hl,tag_transfer ha hb hz hl ?_,e,h1,h2⟩
  intro k hk
  rw [h k hk,← perm_tag M Y e,h1,h2]

theorem grow_equiv {M : Matrix (Wing V K) (Wing V K) ℤ} {Y : Matrix (Wing V K) K ℤ}
    (D : Matrix K K ℤ) (e : Wing V K ≃ Wing V K) :
    let g := Equiv.sumCongr e (Equiv.refl K)
    (grow M Y D).submatrix g g = grow (M.submatrix e e) (Y.submatrix e id) D := by
  ext (i|i) (j|j) <;> rfl

theorem split_matrix {M : Matrix (V ⊕ K) (V ⊕ K) ℤ} (h : Adjacency M) :
    ∃ A Z D, Adjacency (A : Matrix V V ℤ) ∧ ConnectedDS.Binary Z ∧ M = grow A Z D := by
  refine ⟨M.toBlocks₁₁,M.toBlocks₁₂,M.toBlocks₂₂,h.reindex Sum.inl,
    fun i j => h.bits (.inl i) (.inr j),?_⟩
  ext (i|i) (j|j)
  · rfl
  · rfl
  · exact congrArg (fun N : Matrix (V ⊕ K) (V ⊕ K) ℤ => N (.inl j) (.inr i)) h.symm
  · rfl

theorem restore_core {M : Matrix (Core V K) (Core V K) ℤ}
    (ha : Adjacency A) (hz : ConnectedDS.Binary Z) (hm : Adjacency M)
    (h : ∀ k, k ≤ 10 → ∀ i j,
      (core A Z ^ k) (.inr i) (.inr j) = (M ^ k) (.inr i) (.inr j)) :
    ∃ (B : Matrix V V ℤ) (L : Matrix V K ℤ), Adjacency B ∧ ConnectedDS.Binary L ∧
      (∀ k, k ≤ 2 → tagPow A Z k = tagPow B L k) ∧
      ∃ e : Core V K ≃ Core V K, M.submatrix e e = core B L ∧ ∀ i, e (.inr i) = .inr i := by
  obtain ⟨N,Y,D,hn,hy,rfl⟩ := split_matrix hm
  have hp (k : ℕ) (hk : k ≤ 8+2) :
      ports (arm A Z) (start V K) (clique K) k = ports N Y D k := Matrix.ext (h k hk)
  obtain ⟨rfl,hh⟩ := deletion hp
  obtain ⟨B,L,hb,hl,ht,e,he,he'⟩ := restore_arm ha hz hn hy hh
  refine ⟨B,L,hb,hl,ht,Equiv.sumCongr e (Equiv.refl K),?_,fun _ => rfl⟩
  rw [grow_equiv,he,he']
  rfl

end Arms

end Reader
end ConnectedDS
