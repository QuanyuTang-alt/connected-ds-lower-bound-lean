module

public import ConnectedDS.Copies
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Reader

set_option linter.unusedSectionVars false

variable {V J I : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  [Fintype I] [DecidableEq I]

variable {F : Matrix V J ℝ} {M : Matrix V V ℝ} {Z : ℝ}

variable {s b : Finset V} {U H : Type} [Fintype U] [Fintype H] [DecidableEq U] [DecidableEq H]
namespace Copies
variable (C : Copies M s b)

theorem mult_pos (j : b) : 0 < C.mult j :=
  card_pos.mpr ⟨j.val,mem_filter.mpr ⟨mem_univ _,C.fixes _⟩⟩

theorem outside (i : V) (hi : (C.dst i).val ∉ s) : (C.dst i).val = i :=
  congrArg Subtype.val (C.fixes ⟨i,by by_contra he;exact hi (C.hits _ he)⟩)

theorem mult_one {j : b} (hj : j.val ∉ s) : C.mult j = 1 := by
  apply card_eq_one.mpr
  refine ⟨j.val,?_⟩
  ext i
  simp only [mem_filter,mem_univ,true_and,mem_singleton]
  constructor
  · intro h
    exact (C.outside i (by rwa [h])).symm.trans (congrArg Subtype.val h)
  · rintro rfl
    exact C.fixes j

@[expose] def index (hs : s ⊆ b) (i : s) : ↥b := ⟨i.val,hs i.property⟩

@[expose] def fibre (j : b) : Fin (C.mult j) ≃ {i : V // C.dst i = j} :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype];rfl)).symm

theorem prod_inside (h : Support M F Z) (u : Sole F Z s b) (e : H ≃ ↥s) :
    (∏ i : H, (C.mult (index u.sub (e i)) : ℝ)) = Z := by
  refine Eq.trans ?_ (C.product h u)
  let f : ↥s → ↥b := index u.sub
  rw [show (∏ i : H, (C.mult (index u.sub (e i)) : ℝ)) =
    ∏ i : s, (C.mult (f i) : ℝ) from e.prod_comp (fun i => (C.mult (f i) : ℝ))]
  have hfi : Function.Injective f := fun _ _ he => Subtype.ext
    (congrArg (Subtype.val : ↥b → V) he)
  rw [show (∏ i : s, (C.mult (f i) : ℝ)) = ∏ i ∈ univ.image f, (C.mult i : ℝ) by rw [prod_image hfi.injOn]]
  apply prod_subset (subset_univ _)
  intro j _ hj
  have he : j.val ∉ s := fun hs => hj (mem_image.mpr ⟨⟨j.val,hs⟩,mem_univ _,Subtype.ext rfl⟩)
  simp [C.mult_one he]

@[expose] def size (hs : s ⊆ b) (e : H ≃ ↥s) (i : H) :=
  C.mult (index hs (e i))

@[expose] def point (hs : s ⊆ b) (e : H ≃ ↥s) (i : H) (j : Fin (C.size hs e i)) :=
  (C.fibre (index hs (e i)) j).val

theorem dest (hs : s ⊆ b) (e : H ≃ ↥s) (i : H) (j : Fin (C.size hs e i)) :
    (C.dst (C.point hs e i j)).val = (e i).val :=
  congrArg Subtype.val (C.fibre (index hs (e i)) j).property

theorem within (hs : s ⊆ b) (e : H ≃ ↥s) (i : H) (j : Fin (C.size hs e i)) :
    M (C.point hs e i j) = M (e i).val := by
  rw [C.agrees (C.point hs e i j),C.dest]

theorem inj (hs : s ⊆ b) (e : H ≃ ↥s) :
    Function.Injective (fun k : Σ i : H, Fin (C.size hs e i) => C.point hs e k.1 k.2) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  change C.point hs e i j = C.point hs e k l at h
  have hh : i = k := e.injective (Subtype.ext ((C.dest hs e i j).symm.trans
    ((congrArg (fun v => (C.dst v).val) h).trans (C.dest hs e k l))))
  subst k
  have he : j = l := (C.fibre _).injective (Subtype.ext h)
  rw [he]

theorem has (hs : s ⊆ b) (e : H ≃ ↥s) (v : V) (hv : (C.dst v).val ∈ s) :
    ∃ i j, C.point hs e i j = v := by
  obtain ⟨i,hi⟩ := e.surjective ⟨_,hv⟩
  have he : C.dst v = index hs (e i) := by rw [hi]; rfl
  obtain ⟨j,hj⟩ := (C.fibre _).surjective ⟨v,he⟩
  exact ⟨i,j,congrArg Subtype.val hj⟩

end Copies

end Reader
end ConnectedDS
