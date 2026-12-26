module

public import ConnectedDS.Definitions
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Order.Setoid.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith

public section
open scoped Classical
namespace ConnectedDS

/-- Relabelling vertices preserves the characteristic polynomial over the integers. -/
theorem adjPoly_eq_of_iso {N : ℕ} {G H : SimpleGraph (Fin N)}
    (e : G ≃g H) : adjPoly G = adjPoly H := by
  unfold adjPoly
  rw [← e.reindex_adjMatrix ℤ, Matrix.charpoly_reindex]

/-- Restrict the same graph isomorphism relation to the connected DS graphs. -/
@[expose] def connectedIsoSetoid (N : ℕ) :
    Setoid {G : SimpleGraph (Fin N) // G.Connected ∧ IsDS G} :=
  Setoid.comap (fun G => ⟨G.val, G.property.2⟩) (isoSetoid N)

/-- The connected subfamily counted by the construction. -/
@[expose] noncomputable def connectedCount (N : ℕ) : ℕ :=
  Nat.card (Quotient (connectedIsoSetoid N))

/-- Forgetting connectedness embeds connected DS classes into all DS classes. -/
theorem connectedCount_le_count (N : ℕ) : connectedCount N ≤ count N := by
  rw [connectedCount, connectedIsoSetoid, Setoid.comap_eq, count]
  exact Nat.card_le_card_of_injective _ (Setoid.kerLift_injective _)

/-- Distinct spectra give a lower bound on the unlabelled count without a
factor of N! in the denominator. -/
theorem connectedCount_ge_of_distinct {N : ℕ} {ι : Type} [Finite ι]
    (F : ι → SimpleGraph (Fin N))
    (connected : ∀ i, (F i).Connected)
    (ds : ∀ i, IsDS (F i))
    (distinct : Function.Injective (fun i => adjPoly (F i))) :
    Nat.card ι ≤ connectedCount N := by
  let g : ι → {G : SimpleGraph (Fin N) // G.Connected ∧ IsDS G} :=
    fun i => ⟨F i, connected i, ds i⟩
  let f : ι → Quotient (connectedIsoSetoid N) := fun i => Quotient.mk (connectedIsoSetoid N) (g i)
  apply Nat.card_le_card_of_injective f
  intro i j hij
  have hiso : Nonempty (F i ≃g F j) := Quotient.exact
    (show Quotient.mk (connectedIsoSetoid N) (g i) = Quotient.mk (connectedIsoSetoid N) (g j) from hij)
  obtain ⟨e⟩ := hiso
  exact distinct (adjPoly_eq_of_iso e)

/-- The image loss counts k - 1 for a fibre of size k. At most twice
that loss many inputs belong to nonsingleton fibres. -/
theorem collision_bound {α β : Type} (s : Finset α) (f : α → β) :
    (s.filter fun i => ∃ j ∈ s, j ≠ i ∧ f j = f i).card ≤
      2 * (s.card - (s.image f).card) := by
  classical
  let bad := s.filter fun i => ∃ j ∈ s, j ≠ i ∧ f j = f i
  let rep := (s.image f).attach.image fun b =>
    (Finset.mem_image.mp b.property).choose
  have hr : rep ⊆ s := by
    intro i hi
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_image.mp b.property).choose_spec.1
  have hir : Set.InjOn f rep := by
    intro i hi j hj hij
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hj
    have e : b = c := Subtype.ext <|
      (Finset.mem_image.mp b.property).choose_spec.2.symm.trans
        (hij.trans (Finset.mem_image.mp c.property).choose_spec.2)
    subst c
    rfl
  have hcard : (s.image f).card ≤ rep.card := by
    have hsub : s.image f ⊆ rep.image f := by
      intro b hb
      refine Finset.mem_image.mpr ⟨(Finset.mem_image.mp hb).choose, ?_,
        (Finset.mem_image.mp hb).choose_spec.2⟩
      exact Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_attach _ _, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hbad : (bad ∩ rep).image f ⊆ (s \ rep).image f := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hib, hir'⟩ := Finset.mem_inter.mp hi
    obtain ⟨_, j, hj, hne, he⟩ := Finset.mem_filter.mp hib
    exact Finset.mem_image.mpr ⟨j, Finset.mem_sdiff.mpr
      ⟨hj, fun hjr => hne (hir hjr hir' he)⟩, he⟩
  have hc : (bad ∩ rep).card ≤ (s \ rep).card := by
    rw [← Finset.card_image_of_injOn (f := f)
      (s := bad ∩ rep) (fun _ hi _ hj => hir (Finset.mem_inter.mp hi).2 (Finset.mem_inter.mp hj).2)]
    exact (Finset.card_le_card hbad).trans Finset.card_image_le
  have hd : (bad \ rep).card ≤ (s \ rep).card := by
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hb, hnr⟩ := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hb).1, hnr⟩
  have hsplit := Finset.card_sdiff_add_card_inter bad rep
  rw [Finset.card_sdiff_of_subset hr] at hc hd
  change bad.card ≤ _
  omega

end ConnectedDS
