module

public import ConnectedDS.Pole
public import ConnectedDS.Sample
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
open Polynomial Finset
open scoped Classical
noncomputable section
namespace ConnectedDS
variable {I K : Type} {d e : ℕ} {h k : ℝ}

theorem loss_congr {α β : Type} {S : Finset α} {f g : α → β}
    (h : ∀ x ∈ S, f x = g x) : loss S f = loss S g := by
  rw [loss, loss, Finset.image_congr h]

namespace Pole

structure Bound (P : Pole) (e : ℕ) (k : ℝ) : Prop where
  den : Fits P.den e k
  con : Fits P.R e k
  slope : Fits P.slope e k

variable (P : Pole)

@[expose] def raw (u : I → ℤ[X] × ℤ[X]) : I ⊕ I → ℤ[X] :=
  Sum.elim (fun i => P.den * (u i).1 - P.R * (u i).2) (fun i => -(P.slope * (u i).2))

theorem raw_fits (hb : P.Bound e k) {u : I → ℤ[X] × ℤ[X]}
    (hu : ∀ i, Fits (u i).1 d h ∧ Fits (u i).2 d h) (i : I ⊕ I) :
    Fits (P.raw u i) (e+d) (2 * (k*h)) := by
  rw [two_mul]
  cases i with
  | inl j => exact (hb.den.mul (hu j).1).sub (hb.con.mul (hu j).2)
  | inr j =>
    have hf := (hb.slope.mul (hu j).2).neg
    exact hf.mono le_rfl (le_add_of_nonneg_right hf.nonneg)

theorem raw_value {u : I → ℤ[X] × ℤ[X]}
    (hu : ∀ i, Fits (u i).1 d h ∧ Fits (u i).2 d h) :
    ratPoly ∘ P.raw u = P.outputs (PairSpace.pack d u) := by
  funext i
  cases i <;> simp [raw, outputs, PairSpace.polys_pack hu]

theorem specialize_value {u : Finset K → ℤ[X] × ℤ[X]}
    (hu : ∀ i, Fits (u i).1 d h ∧ Fits (u i).2 d h) (z : ℤ) :
    P.read z (PairSpace.pack d u) = ratPoly ∘ specialize P.den (P.num z) u := by
  funext i
  rw [read, ← P.raw_value hu]
  simp only [Function.comp_apply, specialize, num, raw, Sum.elim_inl, Sum.elim_inr, map_sub,
    map_add, map_neg, map_mul, ratPoly_C, Polynomial.smul_eq_C_mul]
  ring

theorem loss_eq {S : Finset (Finset K → ℤ[X] × ℤ[X])}
    (hs : ∀ u ∈ S, ∀ i, Fits (u i).1 d h ∧ Fits (u i).2 d h) (z : ℤ) :
    loss (distinct S (PairSpace.pack d)) (P.read z) =
      loss S (specialize P.den (P.num z)) := by
  have hinj : Function.Injective
      (fun x : Finset K → ℤ[X] => ratPoly ∘ x) :=
    fun _ _ he => funext fun i => ratPoly_injective (congrFun he i)
  rw [distinct, loss_relabel _ (PairSpace.pack_injOn S hs),
    ← loss_post_injective S (specialize P.den (P.num z)) hinj]
  exact loss_congr fun u hu => P.specialize_value (hs u hu) z

theorem data {S : Finset (I → ℤ[X] × ℤ[X])} {β : Type} (z : β → ℤ)
    (hs : ∀ u ∈ S, ∀ i, Fits (u i).1 d h ∧ Fits (u i).2 d h)
    (hb : P.Bound e k) :
    Nonempty (AffineData (distinct S (PairSpace.pack d)) (P.container I d)
      (fun b => (z b : ℚ)) (fun b => P.read (z b)) (Rows I (e+d)) (2 * (k*h))) := by
  apply affine_data_of_outputs P.outputs P.outputs_injective
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_distinct.mp hx
    exact ⟨P.raw u, P.raw_fits hb (hs u hu), P.raw_value (hs u hu)⟩
  · exact fun _ _ _ _ _ he i => congrFun he i
  · exact fun _ _ _ _ _ he => P.sub_mem_container _ he

end Pole
end ConnectedDS
