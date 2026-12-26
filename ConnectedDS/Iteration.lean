module

public import ConnectedDS.Partial
public import ConnectedDS.ChooseAttachment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
open Polynomial Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

@[expose] def distinct {α β : Type} (S : Finset α) (f : α → β) := S.image f

theorem distinct_le {α β : Type} (S : Finset α) (f : α → β) : (distinct S f).card ≤ S.card :=
  card_image_le

theorem mem_distinct {α β : Type} {S : Finset α} {f : α → β} {y : β} :
    y ∈ distinct S f ↔ ∃ x ∈ S, f x = y := mem_image

theorem loss_comp {α β γ : Type} (S : Finset α) (f : α → β) (g : β → γ) :
    loss S (g ∘ f) = loss S f + loss (distinct S f) g := by
  unfold distinct
  have h₁ : (S.image f).card ≤ S.card := card_image_le
  have h₂ : ((S.image f).image g).card ≤ (S.image f).card := card_image_le
  unfold loss
  rw [← image_image]
  omega

theorem loss_post_injective {α β γ : Type} (S : Finset α) (f : α → β) {g : β → γ}
    (hg : Function.Injective g) :
    loss S (g ∘ f) = loss S f := by
  rw [loss_comp]
  simp [loss, distinct, card_image_of_injective _ hg]

variable {K Ω : Type} [DecidableEq K] [Fintype K] [Fintype Ω]

/-- The uniform average on a product is unchanged by resampling one
coordinate. This version needs neither a measure nor division. -/
theorem sum_resample (i : K) (f : (K → Ω) → ℝ) :
    (Fintype.card Ω : ℝ) * ∑ w, f w =
      ∑ w : K → Ω, ∑ x : Ω, f (Function.update w i x) := by
  let swap := fun p : (K → Ω) × Ω => (Function.update p.1 i p.2, p.1 i)
  have hi : Function.Involutive swap := by
    intro p
    simp [swap, Function.update_idem]
  have he := Equiv.sum_comp (Function.Involutive.toPerm swap hi)
    (fun p : (K → Ω) × Ω => f p.1)
  simp only [Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at he
  exact he.symm

/-- The finite one-variable bound, stated for the cleared pair
representation. M bounds the number of distinct inputs. -/
@[expose] def StepBound (K : Type) (a b : Ω → ℤ[X]) (M d : ℕ) (h ε : ℝ) : Prop :=
  ∀ T : Finset (Finset K → ℤ[X] × ℤ[X]), T.card ≤ M →
    (∀ p ∈ T, ∀ I, Fits (p I).1 d h ∧ Fits (p I).2 d h) →
    ∑ x : Ω, (loss T (specialize (a x) (b x)) : ℝ) ≤
      Fintype.card Ω * (ε * T.card)

variable {a b : Ω → ℤ[X]} {d e M : ℕ} {h k ε : ℝ}

@[expose] def prefixMap (J : Finset K) (a b : Ω → ℤ[X]) (w : K → Ω) :=
  partialList J (a ∘ w) (b ∘ w)

omit [Fintype K] [Fintype Ω] in
theorem prefixMap_update {i : K} {J : Finset K} (hi : i ∉ J)
    (a b : Ω → ℤ[X]) (w : K → Ω) (x : Ω) :
    prefixMap (insert i J) a b (Function.update w i x) =
    specialize (a x) (b x) ∘ pairs i ∘ prefixMap J a b w := by
  have he : prefixMap J a b (Function.update w i x) = prefixMap J a b w := by
    apply partialList_congr <;> intro j hj <;>
      simp [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
  unfold prefixMap at *
  rw [partialList_insert hi, he]
  simp

theorem prefix_bound (S : Finset (Finset K → ℤ[X])) (hs : S.card ≤ M)
    (hc : ∀ c ∈ S, ∀ I, Fits (c I) d h)
    (ha : ∀ x, Fits (a x) e k) (hb : ∀ x, Fits (b x) e k)
    (hh : 0 ≤ h) (hk : 1 ≤ 2 * k) (hε : 0 ≤ ε)
    (step : StepBound K a b M (d + Fintype.card K * e) (h * (2 * k) ^ Fintype.card K) ε)
    (i : K) (J : Finset K) (w : K → Ω) :
    ∑ x : Ω, (loss (distinct S (pairs i ∘ prefixMap J a b w)) (specialize (a x) (b x)) : ℝ) ≤
      Fintype.card Ω * (ε * S.card) := by
  have ht : (distinct S (pairs i ∘ prefixMap J a b w)).card ≤ S.card := distinct_le _ _
  refine (step _ (ht.trans hs) ?_).trans ?_
  · intro p hp I
    obtain ⟨c, hc', rfl⟩ := mem_distinct.mp hp
    have aux : ∀ I, Fits (prefixMap J a b w c I) (d + Fintype.card K * e)
        (h * (2 * k) ^ Fintype.card K) := by
      intro I
      have hJ := card_le_univ J
      exact (partialList_fits (hc c hc') (a := a ∘ w) (b := b ∘ w)
        (fun j => ha (w j)) (fun j => hb (w j)) J I).mono
          (Nat.add_le_add_left (Nat.mul_le_mul_right e hJ) d)
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk hJ) hh)
    exact ⟨aux _, (aux _).neg⟩
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) hε)
      (Nat.cast_nonneg _)

/-- Successive evaluation. Apply the one-step result only to the distinct
lists at that stage, with the previous choices held fixed. -/
theorem iteration_prefix [Nonempty Ω] (S : Finset (Finset K → ℤ[X])) (hs : S.card ≤ M)
    (hc : ∀ c ∈ S, ∀ I, Fits (c I) d h)
    (ha : ∀ x, Fits (a x) e k) (hb : ∀ x, Fits (b x) e k)
    (hh : 0 ≤ h) (hk : 1 ≤ 2 * k) (hε : 0 ≤ ε)
    (step : StepBound K a b M (d + Fintype.card K * e) (h * (2 * k) ^ Fintype.card K) ε)
    (J : Finset K) :
    ∑ w : K → Ω, (loss S (prefixMap J a b w) : ℝ) ≤
      Fintype.card (K → Ω) * (J.card * ε * S.card) := by
  induction J using Finset.induction_on with
  | empty => simp [prefixMap, loss]
  | @insert i J hi ih =>
    let f := fun w : K → Ω => (loss S (prefixMap J a b w) : ℝ)
    let g := fun w : K → Ω => (loss S (prefixMap (insert i J) a b w) : ℝ)
    have ht (w : K → Ω) :
        ∑ x, g (Function.update w i x) ≤ Fintype.card Ω * f w +
          Fintype.card Ω * (ε * S.card) := by
      have hst := prefix_bound S hs hc ha hb hh hk hε step i J w
      simp only [g, prefixMap_update hi, loss_comp S (pairs i ∘ prefixMap J a b w),
        loss_post_injective _ _ (pairs_injective i), Nat.cast_add, sum_add_distrib,
        sum_const, card_univ, nsmul_eq_mul]
      refine add_le_add ?_ ?_
      · exact le_rfl
      · exact hst
    have hpos : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
    refine le_of_mul_le_mul_left ?_ hpos
    rw [sum_resample i]
    refine (sum_le_sum (fun w _ => ht w)).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left ih hpos.le) le_rfl).trans ?_
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by ring)

theorem iteration [Nonempty Ω] (S : Finset (Finset K → ℤ[X])) (hs : S.card ≤ M)
    (hc : ∀ c ∈ S, ∀ I, Fits (c I) d h)
    (ha : ∀ x, Fits (a x) e k) (hb : ∀ x, Fits (b x) e k)
    (hh : 0 ≤ h) (hk : 1 ≤ 2 * k) (hε : 0 ≤ ε)
    (step : StepBound K a b M (d + Fintype.card K * e) (h * (2 * k) ^ Fintype.card K) ε) :
    ∑ w : K → Ω, (loss S (fun c => evaluateList c (a ∘ w) (b ∘ w)) : ℝ) ≤
      Fintype.card (K → Ω) * (Fintype.card K * ε * S.card) := by
  have he := iteration_prefix S hs hc ha hb hh hk hε step univ
  have hf : ∀ w, prefixMap (univ : Finset K) a b w =
      (fun p : ℤ[X] => fun _ : Finset K => p) ∘
      (fun c => evaluateList c (a ∘ w) (b ∘ w)) := by
    intro w
    funext c I
    exact partialList_univ _ _ _ _
  have hinj : Function.Injective (fun p : ℤ[X] => fun _ : Finset K => p) :=
    fun _ _ h' => congrFun h' ∅
  simpa only [hf, loss_post_injective _ _ hinj, card_univ] using he

end ConnectedDS
