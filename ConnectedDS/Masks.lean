module

public import ConnectedDS.Aligned
public import ConnectedDS.HushRest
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
variable {B d : ℕ} {R K L D : Type} {a b : Fin B → L}
  {T : Board B R K L D} {u : Mirror (Fin B) (Fin B)}

@[expose] def Masked (T : Board B R K L D) (a b : Fin B → L) (u : Mirror (Fin B) (Fin B))
    (x y : Fin B → ℝ) :=
  ∀ i, u.apply (T.bitval a i * x) = T.bitval b i * y

namespace Aligned
variable (h : Aligned T d a b u)
include h

theorem mask_one : Masked T a b u 1 1 := by
  intro i;rw [mul_one,mul_one,h.bits]

theorem mask_bit (l : D) : Masked T a b u (T.bitval a l) (T.bitval b l) :=
  fun i => h.pair_mul i l

theorem mask_end {j : Fin B} (he : ∃ e, endAt e j) :
    Masked T a b u (delta j) (delta j) := by
  intro i
  have hh (f : Fin B → ℝ) : f * delta j = f j • delta j := by
    funext k;by_cases e : j = k <;> simp [delta,e]
  have hi := h.end_value he (T.bitval a i)
  rw [h.bits] at hi
  rw [hh,hh,map_smul,h.fix_end he,hi]

theorem mask_some (e : Bool) :
    Masked T a b u (fun j => delta (some e) (region j)) (fun j => delta (some e) (region j)) := by
  have hh : ∃ j : Fin B, endAt e j := by
    have := T.many
    cases e
    · exact ⟨⟨0,by omega⟩,rfl⟩
    · exact ⟨⟨B-1,by omega⟩,show B-1+1=B by omega⟩
  obtain ⟨j,hj⟩ := hh
  have hg : (fun k : Fin B => delta (some e) (region k)) = delta j := by
    funext k
    have he : some e = region k ↔ j = k :=
      ⟨fun he => end_inj hj ((region_end T.many _ e).mp he.symm),
        fun he => he ▸ ((region_end T.many j _).mpr hj).symm⟩
    by_cases hk : j = k <;> simp [delta,he,hk]
  rw [hg]
  exact h.mask_end ⟨_,hj⟩

theorem mask_region (e : Zone) :
    Masked T a b u (fun j => delta e (region j)) (fun j => delta e (region j)) := by
  cases e with
  | some e => exact h.mask_some e
  | none =>
    have he : (fun j : Fin B => delta none (region j)) =
        1 - (fun j => delta (some false) (region j)) - (fun j => delta (some true) (region j)) := by
      funext j;cases hj : region j with
      | none => simp [delta,hj]
      | some b => cases b <;> simp [delta,hj]
    intro i
    rw [he,mul_sub,mul_sub,map_sub,map_sub,h.mask_one i,h.mask_some false i,h.mask_some true i,
      mul_sub,mul_sub]
end Aligned

theorem Masked.perm {x y : Fin B → ℝ} (h : Masked T a b u x y) (r s : R) :
    u.apply (fun j => delta ((T.perm (a j)).symm s) r * x j) =
      (fun j => delta ((T.perm (b j)).symm s) r * y j) := by
  obtain ⟨i,hi⟩ := T.coord r s
  have he (c : Fin B → L) (f : Fin B → ℝ) : T.bitval c i * f =
      (fun j => delta ((T.perm (c j)).symm s) r * f j) := by
    funext j;rw [Pi.mul_apply,Board.bitval,hi,delta_symm]
    simp [delta,Equiv.symm_apply_eq]
  rw [← he,← he,h]

end Cells
end ConnectedDS
