module

public import ConnectedDS.StripFront
public import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Filter Polynomial
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Strip
open PathPoly
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} {S : Strip I n}

/-- Symmetry of the scalar data suffices. The individual link
matrices need not be symmetric, or even repeated. -/
structure Reflects (S : Strip I n) : Prop where
  diag : ∀ i, (S.data i.rev).1 = (S.data i).1
  edge : ∀ i j : Fin n, i.val+1 = j.val → (S.data j.rev).2 = (S.data i).2
  gram : ∀ i, (S.link i)ᵀ * S.link i = ((S.data i).2 : ℝ) • (1 : Matrix I I ℝ)
  final : ∀ i : Fin n, i.val+1 = n → S.link i = 1

namespace Reflects
variable (h : S.Reflects)

@[expose] def flip (h : S.Reflects) : Strip I n where
  data := S.data
  link i := if hi : i.val+1 < n then (S.link (Fin.rev ⟨i.val+1,hi⟩))ᵀ else S.link i
  gram i := by
    split
    · rename_i hi
      rw [transpose_transpose,h.gram,h.edge i ⟨i.val+1,hi⟩ rfl]
    · exact S.gram i

theorem link (i j : Fin n) (he : i.val+1 = j.val) : h.flip.link i = (S.link j.rev)ᵀ := by
  have hi : i.val+1 < n := he ▸ j.isLt
  simp only [flip,dite_eq_left hi,show (⟨i.val+1,hi⟩ : Fin n) = j from Fin.ext he]

@[expose] def reflIndex (I : Type) (n : ℕ) : Equiv.Perm (Fin n × I) :=
  Equiv.prodCongr Fin.revPerm (Equiv.refl I)

theorem adj : S.adj.submatrix (reflIndex I n) (reflIndex I n) = h.flip.adj := by
  ext ⟨i,a⟩ ⟨j,b⟩
  have hij : i.rev.val + 1 = j.rev.val ↔ j.val+1 = i.val := by simp only [Fin.val_rev]; omega
  have hji : j.rev.val + 1 = i.rev.val ↔ i.val+1 = j.val := by simp only [Fin.val_rev]; omega
  have hd : h.flip.data = S.data := rfl
  simp only [Strip.adj,submatrix_apply,of_apply,reflIndex,Equiv.prodCongr_apply,Prod.map,
    Equiv.refl_apply,Fin.revPerm_apply,Fin.rev_inj,h.diag,hd,hij,hji]
  split_ifs
  all_goals first | rfl | omega | rw [h.link i j (by assumption),transpose_apply] |
    rw [h.link j i (by assumption),transpose_apply]

theorem mat (t : ℝ) : (S.mat t).submatrix (reflIndex I n) (reflIndex I n) = h.flip.mat t := by
  let e := reflIndex I n
  change ev t Y • (1 : Matrix (Fin n × I) (Fin n × I) ℝ).submatrix e e -
    ev t T • S.adj.submatrix e e = _
  rw [submatrix_one_equiv,h.adj]
  rfl

include h in
theorem last : S.last.submatrix (reflIndex I n) id = first I n := by
  ext ⟨i,a⟩ b
  have he : i.rev.val + 1 = n ↔ i.val = 0 := by simp only [Fin.val_rev]; omega
  simp only [Strip.last,first,submatrix_apply,of_apply,id_eq,reflIndex,Equiv.prodCongr_apply,Prod.map,
    Equiv.refl_apply,Fin.revPerm_apply]
  by_cases hi : i.rev.val + 1 = n
  · rw [ite_eq_left hi, ite_eq_left (he.mp hi),h.final _ hi]
  · rw [ite_eq_right hi, ite_eq_right (mt he.mpr hi)]

include h in
theorem bottom : ∀ᶠ t : ℝ in atTop, compression (S.mat t) S.last =
    (ev t S.polys.2 / ev t S.polys.1) • (1 : Matrix I I ℝ) := by
  filter_upwards [h.flip.front] with t ht
  rw [compression, ← pair_reindex _ _ _ (reflIndex I n), h.mat, h.last]
  exact ht.top

end Reflects
end Strip
end ConnectedDS
