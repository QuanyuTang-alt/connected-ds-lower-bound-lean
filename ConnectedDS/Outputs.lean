module

public import ConnectedDS.PolyCoordinates

public section
open Module Polynomial
open scoped Classical
noncomputable section
namespace ConnectedDS
variable {I V α β : Type} [AddCommGroup V] [Module ℚ V]

abbrev Rows (I : Type) (e : ℕ) := I × Fin (e+1)

@[expose] def assembleRows (e : ℕ) :
    (Rows I e ⊕ Rows I e → ℚ) →ₗ[ℚ] (I ⊕ I → ℚ[X]) where
  toFun v := Sum.elim
    (fun i => assemble e (fun n => v (.inl (i,n))))
    (fun i => assemble e (fun n => v (.inr (i,n))))
  map_add' := by
    intro x y
    funext i
    cases i <;> exact map_add (assemble e) _ _
  map_smul' := by
    intro r x
    funext i
    cases i with
    | inl j => exact map_smul (assemble e) r (fun n => x (.inl (j,n)))
    | inr j => exact map_smul (assemble e) r (fun n => x (.inr (j,n)))

@[expose] def integralRows (e : ℕ) (u : I ⊕ I → ℤ[X]) : Rows I e ⊕ Rows I e → ℤ :=
  Sum.elim (fun j => (u (.inl j.1)).coeff j.2.val)
    (fun j => (u (.inr j.1)).coeff j.2.val)

theorem ratPoly_coeff (q : ℤ[X]) (n : ℕ) : (ratPoly q).coeff n = (q.coeff n : ℚ) := by
  simp [ratPoly]

theorem assembleRows_integral {u : I ⊕ I → ℤ[X]} {e : ℕ} {H : ℝ}
    (hu : ∀ i, Fits (u i) e H) :
    assembleRows e (fun j => (integralRows e u j : ℚ)) = ratPoly ∘ u := by
  have he (i : I ⊕ I) :
      assemble e (fun n => ((u i).coeff n.val : ℚ)) = ratPoly (u i) := by
    simp_rw [← ratPoly_coeff]
    exact assemble_of_coeff ((ratPoly_degree _).le.trans (hu i).deg)
  funext i
  cases i with
  | inl j => exact he (.inl j)
  | inr j => exact he (.inr j)

/-- The two lists of output polynomials provide paired points for the
affine estimate after reading their finitely many coefficients. -/
theorem affine_data_of_outputs {S : Finset V} {U : Submodule ℚ V}
    {z : β → ℚ} {g : β → V → α} {e : ℕ} {H : ℝ}
    (Y : V →ₗ[ℚ] (I ⊕ I → ℚ[X])) (hinj : Function.Injective Y)
    (hsize : ∀ x ∈ S, ∃ u : I ⊕ I → ℤ[X], (∀ i, Fits (u i) e H) ∧ ratPoly ∘ u = Y x)
    (hline : ∀ b, ∀ x ∈ S, ∀ y ∈ S, g b x = g b y → ∀ i : I,
      Y x (.inl i) + z b • Y x (.inr i) = Y y (.inl i) + z b • Y y (.inr i))
    (hker : ∀ b, ∀ x ∈ S, ∀ y ∈ S, g b x = g b y → x - y ∈ U) :
    Nonempty (AffineData S U z g (Rows I e) H) := by
  choose! u hu he using hsize
  obtain ⟨L,hL⟩ := Y.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  refine ⟨⟨fun x => integralRows e (u x), L.comp (assembleRows e), ?_, ?_, ?_, hker⟩⟩
  · intro x hx
    rw [LinearMap.comp_apply, assembleRows_integral (hu x hx), he x hx]
    exact LinearMap.congr_fun hL x
  · intro x hx i
    cases i with
    | inl j => exact (hu x hx (.inl j.1)).coeff _
    | inr j => exact (hu x hx (.inr j.1)).coeff _
  · intro b x hx y hy hxy
    funext j
    have h := hline b x hx y hy hxy j.1
    rw [← he x hx, ← he y hy] at h
    have h' := congrArg (fun p : ℚ[X] => p.coeff j.2.val) h
    simp only [Function.comp_apply, coeff_add, AddMonoidAlgebra.coeff_smul_apply, ratPoly_coeff,
      smul_eq_mul] at h'
    exact h'

end ConnectedDS
