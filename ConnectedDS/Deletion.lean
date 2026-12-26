module

public import ConnectedDS.Triangular

public section
open Module Finset
open scoped Classical
noncomputable section
namespace ConnectedDS
variable {V : Type} [AddCommGroup V] [Module ℚ V]

@[expose] def Interpolates (C : Finset V) (D : ℕ) : Prop :=
  ∀ f : V → ℚ, ∃ p, Low D p ∧ ∀ x ∈ C, p x = f x

theorem Interpolates.extend {C : Finset V} {D : ℕ} {x : V}
    (h : Interpolates (C.erase x) D)
    (he : ∃ q, Low D q ∧ q x = 1 ∧ ∀ y ∈ C, y ≠ x → q y = 0) :
    Interpolates C D := by
  intro f
  obtain ⟨p, hp, hpf⟩ := h f
  obtain ⟨q, hq, h1, h0⟩ := he
  refine ⟨_, hp.add (hq.const_mul (f x - p x)), ?_⟩
  intro y hy
  by_cases hxy : y = x
  · subst y
    rw [h1, mul_one]
    ring
  · rw [h0 y hy hxy, mul_zero, add_zero, hpf y (mem_erase.mpr ⟨hxy,hy⟩)]

variable [FiniteDimensional ℚ V]

/-- Choose the small spaces before the slicing direction U is known.
On every translate, the points transverse to U admit arbitrary
interpolation at controlled degree. The proof performs the deletions
recursively and restores each point by a determinant correction. -/
theorem deletion_interpolation (S : Finset V) {a b d : ℕ}
    (hc : S.card < b ^ a) (hd : a * b ≤ d) :
    ∃ T : V → Submodule ℚ V, (∀ x ∈ S, finrank ℚ (T x) < a) ∧
      ∀ U : Submodule ℚ V, ∀ C ⊆ S, (∀ x ∈ C, ∀ y ∈ C, y - x ∈ U) →
        (∀ x ∈ C, T x ⊓ U = ⊥) → Interpolates C (finrank ℚ V * d) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨x,hx,ht⟩ := small_tangent hs hc hd
      obtain ⟨T,hT,hI⟩ := ih (S.erase x) (erase_ssubset hx)
        (lt_of_le_of_lt (card_le_card (erase_subset _ _)) hc)
      refine ⟨Function.update T x (tangent S d x), ?_, ?_⟩
      · intro y hy
        by_cases he : y = x
        · subst y
          rw [Function.update_self]
          exact ht
        · rw [Function.update_of_ne he]
          exact hT _ (mem_erase.mpr ⟨he,hy⟩)
      intro U C hC hg hu
      have hi : Interpolates (C.erase x) (finrank ℚ V * d) := by
        apply hI U _ (erase_subset_erase _ hC)
        · exact fun y hy z hz => hg y (mem_erase.mp hy).2 z (mem_erase.mp hz).2
        · exact fun y hy => by
            simpa only [Function.update_of_ne (mem_erase.mp hy).1] using hu y (mem_erase.mp hy).2
      by_cases hxc : x ∈ C
      · apply hi.extend
        apply tangent_separator
        have he := hu x hxc
        rw [Function.update_self] at he
        exact eq_bot_iff.mpr ((tangent_restrict hC (hg x hxc)).trans he.le)
      · rwa [erase_eq_of_notMem hxc] at hi
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      exact ⟨fun _ => ⊥, by simp, fun _ C h _ _ f =>
        ⟨_, Low.const _ 0, by simp [Finset.subset_empty.mp h]⟩⟩

end ConnectedDS
