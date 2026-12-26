module

public import ConnectedDS.AffineSlice

public section
open Finset
open scoped Classical
noncomputable section
namespace ConnectedDS
variable {α β ι τ : Type} [Fintype β]

theorem loss_subtype (C : Finset ι) (g : ι → α) :
    loss (univ : Finset (↥C)) (fun i => g i.val) = loss C g := by
  have he : (univ.image (fun i : ↥C => g i.val)) = C.image g := by
    ext y
    simp
  rw [loss, loss, he, card_univ, Fintype.card_coe]

theorem loss_relabel (C : Finset ι) {f : ι → τ} (hf : Set.InjOn f C) (g : τ → α) :
    loss (C.image f) g = loss C (g ∘ f) := by
  rw [loss, loss, card_image_of_injOn hf, image_image]

theorem loss_remove (C : Finset ι) (r : ι → Prop) [DecidablePred r] (g : ι → α) :
    loss C g ≤ (C.filter (fun x => ¬r x)).card + loss (C.filter r) g := by
  have hc := card_filter_add_card_filter_not (s := C) r
  have hi := card_le_card (image_mono g (filter_subset r C))
  unfold loss
  omega

theorem loss_partition (C : Finset ι) (r : ι → Prop) [DecidablePred r] (g : ι → α)
    (h : ∀ x ∈ C, ∀ y ∈ C, g x = g y → r x → r y) :
    loss C g = loss (C.filter r) g + loss (C.filter (fun x => ¬r x)) g := by
  let A := C.filter r
  let B := C.filter fun x => ¬r x
  have hd : Disjoint (A.image g) (B.image g) := by
    rw [disjoint_left]
    intro z hu hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,he⟩ := mem_image.mp hv
    obtain ⟨hxc,hxr⟩ := mem_filter.mp hx
    obtain ⟨hyc,hyr⟩ := mem_filter.mp hy
    exact hyr (h x hxc y hyc he.symm hxr)
  have hc : A.card + B.card = C.card := card_filter_add_card_filter_not (s := C) r
  have hi : (A.image g).card + (B.image g).card = (C.image g).card := by
    rw [← card_union_of_disjoint hd, ← image_union, show A ∪ B = C from filter_union_filter_not_eq _ _]
  have h₁ : (A.image g).card ≤ A.card := card_image_le
  have h₂ : (B.image g).card ≤ B.card := card_image_le
  change loss C g = loss A g + loss B g
  unfold loss
  omega

/-- Sum a bound on every slice when different slices cannot collide.
The slicing function need not have a finite codomain. -/
theorem sum_loss_slices (S : Finset ι) (f : ι → τ) (g : β → ι → α) (c : ℝ)
    (he : ∀ b, ∀ x ∈ S, ∀ y ∈ S, g b x = g b y → f x = f y)
    (h : ∀ C ⊆ S, (∀ x ∈ C, ∀ y ∈ C, f x = f y) →
      ∑ b, (loss C (g b) : ℝ) ≤ c * C.card) :
    ∑ b, (loss S (g b) : ℝ) ≤ c * S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨x,hx⟩ := hs
      let r := fun y => f y = f x
      let A := S.filter r
      let B := S.filter fun y => ¬r y
      have hA : A ⊆ S := filter_subset _ _
      have hB : B ⊂ S := filter_ssubset.mpr ⟨x,hx,not_not.mpr rfl⟩
      have ha := h A hA fun y hy z hz => Eq.trans (mem_filter.mp hy).2 (mem_filter.mp hz).2.symm
      have hb := ih B hB (fun b u hu v hv => he b u (hB.1 hu) v (hB.1 hv))
        (fun C hc => h C (hc.trans hB.1))
      have hl (b : β) : loss S (g b) = loss A (g b) + loss B (g b) :=
        loss_partition S r _ (fun u hu v hv eq hr => (he b u hu v hv eq).symm.trans hr)
      simp_rw [hl, Nat.cast_add]
      rw [sum_add_distrib]
      refine (add_le_add ha hb).trans_eq ?_
      rw [← mul_add, ← Nat.cast_add, show A.card + B.card = S.card from
        card_filter_add_card_filter_not (s := S) r]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs, loss]

end ConnectedDS
