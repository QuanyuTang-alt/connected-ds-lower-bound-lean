module

public import ConnectedDS.AllCells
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
variable {B d : ℕ} {R K L D X W : Type}
  {T : Board B R K L D} {a : Fin B → L} {P : Marked X K}
  {Q : Marked W (K ⊕ Code R D d)}
  [Fintype X] [Fintype W] [Fintype R]

namespace Comparison
variable (M : Comparison T a P d Q)

@[expose] def place (x : Site B R) : W := (M.all_nodes x).choose
theorem loc (x : Site B R) : M.Located (M.place x) x.1 x.2 := (M.all_nodes x).choose_spec

theorem place_inj : Function.Injective M.place := by
  rintro ⟨j,z⟩ ⟨k,t⟩ h
  have hj : M.Located (M.place (k,t)) j z := by rw [← h];exact M.loc (j,z)
  have hk : M.Located (M.place (k,t)) k t := M.loc (k,t)
  have he := M.one_kind hj.has hk.has
  have ha := hj.whereAt
  rw [he,hk.whereAt] at ha
  have hkj : k = j := Fin.ext (Nat.cast_injective ha)
  subst k
  congr 1
  rcases z with z|⟨r,p⟩ <;> rcases t with t|⟨s,q⟩ <;> simp [kind] at he
  · rw [he]
  · subst s
    have hp : p = q := by
      apply wave_inj
      intro i
      have hs := flat_static (B := B) r (f := wave i) (by rw [dotProduct_comm,wave_spin])
      have hh := (hj.view _ hs).symm.trans (hk.view _ hs)
      simpa [flat,slab,sheet,delta] using hh
    rw [hp]

omit [Fintype R] in
theorem role_static (t : Kind R) : Static (B := B) (role t) := by
  refine ⟨fun j r => ?_,fun _ _ _ _ => rfl⟩
  simp [role,kind,dotProduct,← sum_mul,spin_sum]

theorem visit {f : Site B R → ℝ} (h : Static f) (x : Site B R) :
    M.probe f (M.place x) = f x := (M.loc x).view f h

theorem uncovered {w : W} (h : w ∉ Set.range M.place) : M.Outside w := by
  intro t ht
  let z := M.probe (role t)
  let U : Finset W := univ.image M.place
  have he : (∑ w ∈ U, z w) = ∑ w, z w := by
    rw [sum_image M.place_inj.injOn]
    exact (sum_congr rfl (fun i _ => M.visit (role_static t) i)).trans
      (M.probe_sum (M.whole t)).symm
  have hn : w ∉ U := by simpa [U,Set.mem_range] using h
  have hh := sum_le_sum_of_subset_of_nonneg (subset_univ (insert w U))
    (f := z) (fun i _ _ => (M.probe_binary (M.whole t) i).bounds.1)
  have hz : z w = 1 := ht
  rw [sum_insert hn,he,hz] at hh
  linarith

theorem sum_place (f : W → ℝ) (h : ∀ w, M.Outside w → f w = 0) :
    ∑ w, f w = ∑ x, f (M.place x) := by
  rw [← sum_image M.place_inj.injOn]
  symm
  apply sum_subset (subset_univ _)
  intro w _ hw
  apply h w (M.uncovered _)
  simpa [Set.mem_range] using hw

theorem against {f : Site B R → ℝ} (hf : Static f) (w : W) :
    (Q.adj *ᵥ M.probe f) w = (fun x => Q.adj w (M.place x)) ⬝ᵥ f := by
  rw [mulVec,dotProduct,M.sum_place _ (by
    intro i hi;simp only [M.outside_static hi hf,mul_zero])]
  exact sum_congr rfl (fun i _ => congrArg _ (M.visit hf i))

end Comparison

end Cells
end ConnectedDS
