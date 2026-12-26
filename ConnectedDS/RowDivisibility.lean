module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

public section
open Matrix Finset
noncomputable section
namespace ConnectedDS
variable {R F ι : Type} [CommRing R] [CommRing F] [Fintype ι] [DecidableEq ι]

/-- Lift a dependence on other rows along a surjective ring map. It
suffices to preserve the image and make the replaced determinant zero. -/
theorem lift_row_combination (φ : R →+* F) (hs : Function.Surjective φ)
    (M : Matrix ι ι R) (i : ι) {v : ι → F}
    (h : v ∈ Submodule.span F ((M.map φ) '' {j | j ≠ i})) :
    ∃ u : ι → R, (∀ k, φ (u k) = v k) ∧ (M.updateRow i u).det = 0 := by
  induction h using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨j,hj,rfl⟩ := hv
    exact ⟨M j, fun _ => rfl, Matrix.det_updateRow_eq_zero hj⟩
  | zero =>
    refine ⟨0, fun _ => map_zero _, ?_⟩
    simpa using M.det_updateRow_smul i (0 : R) 0
  | add x y _ _ hx hy =>
    obtain ⟨u,hu,heu⟩ := hx
    obtain ⟨w,hw,hew⟩ := hy
    exact ⟨u + w, fun k => by simp [hu,hw], by rw [det_updateRow_add, heu, hew, add_zero]⟩
  | smul a x _ hx =>
    obtain ⟨u,hu,heu⟩ := hx
    obtain ⟨c,rfl⟩ := hs a
    exact ⟨c • u, fun k => by simp [hu], by rw [det_updateRow_smul, heu, mul_zero]⟩

/-- Every row beyond a spanning family after reduction contributes
one factor of the generator of the reduction ideal. This applies to
a prime of ℤ as well as to evaluation in a polynomial ring. -/
theorem det_dvd_rows (φ : R →+* F) (hs : Function.Surjective φ) {p : R}
    (hp : ∀ z, φ z = 0 → p ∣ z) (M : Matrix ι ι R) (s : Finset ι)
    (h : ∀ i ∈ s, (M.map φ) i ∈ Submodule.span F ((M.map φ) '' {j | j ∉ s})) :
    p ^ s.card ∣ M.det := by
  induction s using Finset.induction_on generalizing M with
  | empty => simp
  | @insert i s hi ih =>
    have hr : (M.map φ) i ∈ Submodule.span F ((M.map φ) '' {j | j ≠ i}) := by
      apply Submodule.span_mono _ (h i (mem_insert_self _ _))
      exact Set.image_mono (fun j hj => (not_or.mp (mt mem_insert.mpr hj)).1)
    obtain ⟨u,hu,he⟩ := lift_row_combination φ hs M i hr
    have hv : ∀ j, p ∣ M i j - u j := fun j =>
      hp _ (by rw [map_sub, hu, Matrix.map_apply, sub_self])
    choose v hv' using hv
    let A := M.updateRow i v
    have ha : M.det = p * A.det := by
      have hh : M i = u + p • v := by
        funext j
        exact sub_eq_iff_eq_add'.mp (hv' j)
      have hx : M.updateRow i (u + p • v) = M := by rw [← hh, updateRow_eq_self]
      exact (congrArg Matrix.det hx).symm.trans (by
        rw [det_updateRow_add, he, zero_add, det_updateRow_smul])
    have hm (j : ι) (hj : j ≠ i) : A.map φ j = M.map φ j := by
      funext k
      simp [A, Matrix.updateRow_ne hj]
    have hd : p ^ s.card ∣ A.det := by
      apply ih
      intro j hj
      rw [hm j (by rintro rfl; contradiction)]
      apply Submodule.span_mono _ (h j (mem_insert_of_mem hj))
      rintro _ ⟨k,hk,rfl⟩
      obtain ⟨hne,hk'⟩ := not_or.mp (mt mem_insert.mpr hk)
      exact ⟨k,hk',hm k hne⟩
    rw [ha, card_insert_of_notMem hi, pow_succ']
    exact mul_dvd_mul_left p hd

section Field
variable {K : Type} [Field K]

/-- A family of independent rows remains after discarding at most the
multiplicity of p in the determinant. -/
theorem det_dvd_independent (φ : R →+* K) (hs : Function.Surjective φ) {p : R}
    (hp : ∀ z, φ z = 0 → p ∣ z) (M : Matrix ι ι R) :
    ∃ s : Finset ι, LinearIndependent K (fun i : ↥s => (M.map φ) i.val) ∧
      p ^ (Fintype.card ι - s.card) ∣ M.det := by
  classical
  obtain ⟨t, _, _, ht, hi⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty K (M.map φ)) (Set.empty_subset Set.univ)
  let s := t.toFinset
  have he : (↑s : Set ι) = t := Set.coe_toFinset t
  have hl : LinearIndepOn K (M.map φ) s := by rwa [he]
  refine ⟨s, hl, ?_⟩
  rw [← card_compl]
  apply det_dvd_rows φ hs hp
  intro i _
  rw [show {j | j ∉ sᶜ} = t by ext j; simp [s]]
  exact ht (Set.mem_image_of_mem _ (Set.mem_univ _))

/-- Coincident specialized rows force vanishing with multiplicity. -/
theorem det_dvd_collisions {α : Type} [DecidableEq α] (φ : R →+* K)
    (hs : Function.Surjective φ) {p : R} (hp : ∀ z, φ z = 0 → p ∣ z)
    (M : Matrix ι ι R) (g : ι → α)
    (h : ∀ i j, g i = g j → (M.map φ) i = (M.map φ) j) :
    p ^ (Fintype.card ι - (univ.image g).card) ∣ M.det := by
  obtain ⟨s,hi,hd⟩ := det_dvd_independent φ hs hp M
  have hinj : Set.InjOn g s := by
    intro i h1 j h2 he
    exact congrArg Subtype.val (hi.injective (a₁ := (⟨i,h1⟩ : ↥s)) (a₂ := ⟨j,h2⟩) (h i j he))
  have hc : s.card ≤ (univ.image g).card := by
    rw [← card_image_of_injOn hinj]
    exact card_le_card (image_mono g (subset_univ _))
  exact (pow_dvd_pow _ (Nat.sub_le_sub_left hc _)).trans hd

end Field
end ConnectedDS
