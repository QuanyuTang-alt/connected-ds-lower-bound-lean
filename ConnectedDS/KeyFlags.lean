module

public import ConnectedDS.CellBoard
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Cells

variable {I : Type} {d g : ℕ}

theorem one_entry [Fintype I] (f : I → ℝ) (hb : ∀ i, Binary (f i)) (hs : ∑ i, f i = 1) :
    ∃ j, ∀ i, f i = delta j i := by
  let s := univ.filter (fun i => f i = 1)
  have hc : s.card = 1 := by
    have ht : (s.card : ℝ) = 1 := by
      rw [← hs]
      unfold s
      rw [← sum_boole]
      exact sum_congr rfl fun i _ => by rcases hb i with h|h <;> simp [h]
    exact_mod_cast ht
  obtain ⟨j,hj⟩ := card_eq_one.mp hc
  refine ⟨j,fun i => ?_⟩
  have he : f i = 1 ↔ j = i := by
    have := congrArg (i ∈ ·) hj
    simpa [s,eq_comm (a := i)] using this
  by_cases h : j = i
  · simp [delta,h,he.mpr h]
  · simp [delta,h,(hb i).resolve_right (mt he.mp h)]

theorem perm_of_flag (x : Fin g → Fin g → ℝ) (hb : ∀ i j, Binary (x i j))
    (hr : ∀ i, ∑ j, x i j = 1) (hc : ∀ j, ∑ i, x i j = 1) :
    ∃ e : Equiv.Perm (Fin g), ∀ i j, x i j = delta (e i) j := by
  choose f hf using fun i => one_entry (x i) (hb i) (hr i)
  have hs : Function.Surjective f := by
    intro j
    obtain ⟨i,hi⟩ := one_entry (fun i => x i j) (fun i => hb i j) (hc j)
    refine ⟨i,?_⟩
    by_contra hh
    specialize hi i
    simp [hf,delta,hh] at hi
  exact ⟨Equiv.ofBijective _ ((Finite.surjective_iff_bijective).mp hs),hf⟩

abbrev Flags (I : Type) (d g : ℕ) := Bool ⊕ I × Fin d × Fin g × Fin g
abbrev Letters (I : Type) (d g : ℕ) := I → Fin d → Equiv.Perm (Fin g)

@[expose] def flagFn : Flags I d g → Letters I d g → ℝ
  | .inl b,_ => ind (b = true)
  | .inr (i,k,v,w),l => delta (l i k v) w

theorem flag_perm (F : (Letters I d g → ℝ) →ₗ[ℝ] ℝ) (h : F 1 = 1)
    (hb : ∀ j, Binary (F (flagFn j))) (i : I) (k : Fin d) :
    ∃ e : Equiv.Perm (Fin g), ∀ v w,
      F (flagFn (.inr (i,k,v,w))) = delta (e v) w := by
  apply perm_of_flag (fun v w => F (flagFn (.inr (i,k,v,w)))) (fun _ _ => hb _)
  · intro v
    rw [← map_sum,← h];congr 1
    funext l;rw [Finset.sum_apply,sum_eq_single_of_mem (l i k v) (mem_univ _)]
    · simp [flagFn,delta]
    · intro w _ hw;simp [flagFn,delta,Ne.symm hw]
  · intro w
    rw [← map_sum,← h];congr 1
    funext l;rw [Finset.sum_apply,sum_eq_single_of_mem ((l i k).symm w) (mem_univ _)]
    · simp [flagFn,delta]
    · intro v _ hv;simp [flagFn,delta,mt (Equiv.eq_symm_apply _).mpr hv]

@[expose] def alphabet (I : Type) (d g : ℕ) : Alphabet (Letters I d g) (Flags I d g) where
  flag := flagFn
  binary := by
    rintro (b|⟨i,k,v,w⟩) l
    · exact ind_binary _
    · exact delta_binary _ _
  integral := by
    intro F h hb
    choose l hl using flag_perm F h hb
    refine ⟨l,?_⟩
    rintro ((_ | _)|⟨i,k,v,w⟩)
    · have hz : flagFn (I := I) (d := d) (g := g) (.inl false) = 0 := by
        funext l;simp [flagFn]
      rw [hz,map_zero];rfl
    · have ho : flagFn (I := I) (d := d) (g := g) (.inl true) = 1 := by
        funext l;simp [flagFn]
      rw [ho,h];rfl
    · exact hl _ _ _ _

end Cells
end ConnectedDS
