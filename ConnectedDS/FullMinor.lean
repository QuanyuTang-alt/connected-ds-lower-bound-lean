module

public import ConnectedDS.Nullity
public import ConnectedDS.Gram
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Module Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Walks
variable {I J F : Type} [Fintype I] [DecidableEq I] [Field F]

@[expose] def liftV (F : Type) [Field F] (x : I → ℤ) : I → F := fun i => x i
@[expose] def liftM (F : Type) [Field F] (A : Matrix I I ℤ) := A.map (Int.castRingHom F)

@[expose] def Full (F : Type) [Field F] (v : J → I → ℤ) : Prop :=
  ∀ x : I → F, (∀ j, liftV F (v j) ⬝ᵥ x = 0) → x = 0

@[expose] def square (v : J → I → ℤ) (f : I → J) : Matrix I I ℤ :=
  Matrix.of fun i j => v (f j) i

theorem square_test {v : J → I → ℤ} {f : I → J} (h : ((square v f).det : F) ≠ 0) :
    Full F v := by
  let A := liftM F (square v f)
  have hd : Aᵀ.det ≠ 0 := by
    rw [det_transpose]
    change ((Int.castRingHom F).mapMatrix (square v f)).det ≠ 0
    rw [← RingHom.map_det]
    exact h
  intro x hx
  apply null_ker.mp (null_det.mpr hd)
  exact funext (fun i => hx (f i))

theorem nonzero_square [Fintype J] {v : J → I → ℤ} (h : Full F v) :
    ∃ f : I → J, ((square v f).det : F) ≠ 0 := by
  let A : Matrix I J F := of fun i j => v j i
  have ha : A.rank = Fintype.card I := by
    have hker : LinearMap.ker Aᵀ.mulVecLin = ⊥ :=
      LinearMap.ker_eq_bot'.mpr fun x hx => h x (congrFun hx)
    have hh := Aᵀ.mulVecLin.finrank_range_add_finrank_ker
    have hz := Submodule.finrank_eq_zero.mpr hker
    simpa only [hz,add_zero,finrank_range_mulVecLin,rank_transpose,finrank_pi] using hh
  have he : LinearIndepOn F A.col ∅ := by simp
  obtain ⟨s,_,_,hu,hi⟩ := exists_linearIndepOn_extension he (Set.empty_subset Set.univ)
  let B := A.submatrix id (Subtype.val : s → J)
  have hb : Set.range B.col = A.col '' s := by
    ext x
    exact ⟨fun ⟨j,hj⟩ => ⟨j,j.2,hj⟩, fun ⟨i,hi,hx⟩ => ⟨⟨i,hi⟩,hx⟩⟩
  rw [Set.image_univ,← hb] at hu
  have hs : Submodule.span F (Set.range B.col) = Submodule.span F (Set.range A.col) :=
    le_antisymm (Submodule.span_mono (hb ▸ Set.image_subset_range _ _)) (Submodule.span_le.mpr hu)
  have hl : LinearIndependent F B.col := hi
  have hc : Fintype.card I = Fintype.card s := by
    rw [← ha,← finrank_span_range_col,← hs,finrank_span_eq_card hl]
  let e := Fintype.equivOfCardEq hc
  let f : I → J := fun i => e i
  let P := liftM F (square v f)
  have hp : LinearIndependent F P.col := hl.comp e e.injective
  have hr : P.rank = Fintype.card I := by rw [← finrank_span_range_col,finrank_span_eq_card hp]
  have hd : P.det ≠ 0 := null_det.mp (by have := rank_null P; omega)
  refine ⟨f,?_⟩
  rw [show ((square v f).det : F) = P.det from (Int.castRingHom F).map_det _]
  exact hd

end Walks
end ConnectedDS
