module

public import ConnectedDS.GridDual
public import ConnectedDS.BlindRank
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Module
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Walks
variable {I F : Type} [Fintype I] [Field F] {A : Matrix I I ℤ} {S : Finset (I → ℤ)}
  {H m : ℕ}

theorem marks_bound (h : Detects F A (Subtype.val : ↥S → I → ℤ)) (t : F) :
    left A t ∅ ≤ S.card := by
  let V := invisible A t ∅
  let f : V →ₗ[F] (↥S → F) := {
    toFun := fun x u => liftV F u.val ⬝ᵥ x.val
    map_add' := fun x y => funext fun _ => dotProduct_add _ _ _
    map_smul' := fun c x => funext fun _ => dotProduct_smul _ _ _ }
  have hi : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (h t _ x.2.1 (congrFun hx))
  simpa only [left,finrank_pi,Fintype.card_coe] using
    (LinearMap.finrank_le_finrank_of_injective hi)

variable [DecidableEq I] [CharZero F]

theorem choose_column (hm : Fintype.card I ≤ m) (S : Finset (I → ℤ)) (A : Matrix I I ℤ) :
    ∃ u : I → ℤ, (∀ i, |(u i : ℝ)| ≤ m) ∧
      ∀ t : F, 0 < left A t S → left A t (insert u S) < left A t S := by
  let T := (roots F A).filter fun t => 0 < left A t S
  have hx (t : F) : ∃ x : I → F, t ∈ T → x ∈ invisible A t S ∧ x ≠ 0 := by
    by_cases ht : t ∈ T
    · obtain ⟨x,hx,h⟩ := left_pos.mp (mem_filter.mp ht).2
      exact ⟨x,fun _ => ⟨hx,h⟩⟩
    · exact ⟨0,fun h => (ht h).elim⟩
  choose x hx using hx
  let ι : Fin (m+1) → F := fun i => i.val
  have hi : Function.Injective ι := fun i j he => Fin.ext (Nat.cast_injective he)
  have hd : T.card < Fintype.card (Fin (m+1)) := by
    rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le ((card_filter_le _ _).trans (roots_card.trans hm))
  obtain ⟨y,hy⟩ := Grid.dodge hi T x (fun t ht => (hx t ht).2) hd
  let u : I → ℤ := fun i => (y i).val
  refine ⟨u,fun i => ?_,fun t ht => ?_⟩
  · simp only [u,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (y i).val : (0:ℝ) ≤ (y i).val),Nat.cast_le]
    exact Nat.le_of_lt_succ (y i).isLt
  · have h : t ∈ T := mem_filter.mpr ⟨in_roots ht,ht⟩
    apply drop (hx t h).1
    have he : liftV F u = ι ∘ y := by ext i;simp [u,liftV,ι]
    rw [he,dotProduct_comm]
    exact hy t h

theorem choose_marks (hm : Fintype.card I ≤ m)
    (hs : ∀ u ∈ S, ∀ i, |(u i : ℝ)| ≤ m) (h : ∀ t : F, left A t S ≤ H) :
    ∃ T : Finset (I → ℤ), T.card ≤ S.card+H ∧ (∀ u ∈ T, ∀ i, |(u i : ℝ)| ≤ m) ∧
      Detects F A (Subtype.val : ↥T → I → ℤ) := by
  induction H generalizing S with
  | zero =>
    exact ⟨S,le_rfl,hs,detects_iff.mpr fun t => Nat.eq_zero_of_le_zero (h t)⟩
  | succ H ih =>
    obtain ⟨u,hu,hd⟩ := choose_column (F := F) hm S A
    have h1 (v) (hv : v ∈ insert u S) : ∀ i, |(v i : ℝ)| ≤ m := by
      rcases mem_insert.mp hv with rfl | hv
      · exact hu
      · exact hs v hv
    have h2 (t : F) : left A t (insert u S) ≤ H := by
      have h3 := h t
      have h4 := hd t
      have h5 := left_mono A t (subset_insert u S)
      omega
    obtain ⟨T,hT,hv,hf⟩ := ih h1 h2
    exact ⟨T,by have := card_insert_le u S;omega,hv,hf⟩

end Walks
end ConnectedDS
