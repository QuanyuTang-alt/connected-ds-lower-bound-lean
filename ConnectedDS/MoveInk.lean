module

public import ConnectedDS.MoveSlab
public import ConnectedDS.SpinePorts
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

variable [Fintype R]

namespace Aligned
variable (h : Aligned T d a b u)
include h

theorem move_role (t : Kind R) : T.mover a b u *ᵥ role t = role t := by
  cases t with
  | inl z => rw [role_box]; exact move_box h.ones z
  | inr r => rw [role_flat];exact move_plain 1 r

theorem move_one : T.mover a b u *ᵥ (1 : Site B R → ℝ) = 1 := by
  have he : (1 : Site B R → ℝ) = ∑ t : Kind R, role t := by
    funext v;rw [Finset.sum_apply,sum_eq_single_of_mem (kind v.2) (mem_univ _)]
    · simp [role,delta]
    · intro t _ ht;simp [role,delta,ht]
  rw [he,mulVec_sum]
  exact sum_congr rfl fun t _ => h.move_role t

theorem move_choose (i : Axis) {x y : Fin B → ℝ} (hx : u.apply x = y) :
    T.mover a b u *ᵥ chooseSide i x = chooseSide i y := by
  rw [signal_decomp,signal_decomp,mulVec_add,h.move_role,move_diff hx]

theorem move_stamp (t : Kind R) (m : Mode) (k : Fin d) :
    T.mover a b u *ᵥ stamp t m k.val = stamp t m k.val := by
  cases t with
  | inl z =>
    have he : stamp (B := B) (R := R) (.inl z) m k.val =
        box z (fun j => ind (digit (tally m j) k.val)) := by
      funext v;rcases v with ⟨j,t|⟨r,p⟩⟩ <;> simp [stamp,tag,role_box,box]
    rw [he];exact move_box (h.digits m k) z
  | inr r =>
    have he : stamp (B := B) (.inr r) m k.val =
        slab r (fun j => ind (digit (tally m j) k.val)) 1 := by
      funext v;rcases v with ⟨j,t|⟨s,p⟩⟩ <;> simp [stamp,tag,role_flat,flat,slab,sheet]
    rw [he];exact move_plain _ _

theorem move_ink (c : Code R D d) : T.mover a b u *ᵥ T.ink a d c = T.ink b d c := by
  rcases c with t|⟨e,t⟩|⟨t,m,k⟩|⟨e,r,p,n⟩|⟨i,l⟩|⟨i,l,r⟩|⟨g,l,t⟩
  · exact h.move_role t
  · simp only [Board.ink]
    cases t with
    | inl z => rw [zone_box];exact move_box (h.regions e) _
    | inr r => rw [zone_slice];exact move_plain _ _
  · exact h.move_stamp t m k
  · simp only [Board.ink]
    split
    · exact move_slab (h.mask_region e) r _ rfl
    · exact mulVec_zero _
  · exact h.move_choose i (h.bits l)
  · simp only [Board.ink,half_decomp,mulVec_add]
    rw [flat,move_slab h.mask_one r _ rfl]
    exact congrArg (_ + ·) (move_slab (h.mask_bit l) r _ (by rw [rest_wave,rest_wave]))
  · exact h.move_choose 0 (h.products g l t)

omit [Fintype R] in
theorem ports_mask (r : R) (i : K) :
    Masked T a b u (fun j => ind (T.contact r = some (j,i)))
      (fun j => ind (T.contact r = some (j,i))) := by
  by_cases he : ∃ j, T.contact r = some (j,i)
  · obtain ⟨j,hj⟩ := he
    have hh : (fun k => ind (T.contact r = some (k,i))) = delta j := by
      funext k;by_cases hk : j = k <;> simp [delta,hj,hk]
    rw [hh]
    exact h.mask_end (T.ends hj)
  · push Not at he
    intro l
    have hh : (fun j => ind (T.contact r = some (j,i))) = 0 := by funext j;simp [he]
    rw [hh,mul_zero,map_zero,mul_zero]

theorem move_contacts : T.mover a b u * (T.core a).cols = (T.core b).cols := by
  have hc (c : Fin B → L) (i : K) : (T.core c).cols.col i =
      ∑ r : R, slab r (fun j => ind (T.contact r = some (j,i))) (delta lead) := by
    funext x
    rw [col_eq]
    rcases x with ⟨j,z|⟨s,p⟩⟩
    · change ind False = _
      simp [slab,sheet]
    · change ind (T.contact s = some (j,i) ∧ p = lead) = _
      rw [← ind_mul]
      rw [Finset.sum_apply,sum_eq_single_of_mem s (mem_univ _)]
      · by_cases he : p = lead <;> simp [slab,sheet,delta,he,eq_comm (a := lead)]
      · intro t _ ht;simp [slab,sheet,delta,ht]
  ext x i
  change (T.mover a b u *ᵥ (T.core a).cols.col i) x = (T.core b).cols.col i x
  rw [hc,hc,mulVec_sum]
  apply congrFun
  exact sum_congr rfl fun r _ => move_slab (h.ports_mask r i) r _ rfl

end Aligned

end Cells
end ConnectedDS
