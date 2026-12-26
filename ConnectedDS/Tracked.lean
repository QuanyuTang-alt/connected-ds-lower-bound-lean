module

public import ConnectedDS.Comparison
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

@[expose] def address (B : ℕ) (R X : Type) (m : Mode) : X ⊕ Site B R → ℕ :=
  Sum.elim (fun _ => 0) (fun x => tally m x.1)

@[expose] def addr (t : Kind R) (w : W) : ℝ :=
  M.val.apply (coord (right X (role t)) (address B R X (.inl false))) w

@[expose] def Has (w : W) (t : Kind R) := M.probe (role t) w = 1

theorem tracked (t : Kind R) (m : Mode) :
    Addressed M.val (T.model a P d).adj Q.adj d (right X (role t)) (address B R X m) := by
  have he (k : ℕ) : tag (right X (role t)) (address B R X m) k = right X (stamp t m k) := by
    funext v; cases v <;> simp [tag,stamp,address]
  refine ⟨(M.whole t).1,(M.whole t).2,?_,?_,?_⟩
  · rintro (x|x)
    · exact pow_pos (by decide) _
    · exact lt_of_le_of_lt (tally_le _ _) M.small
  · intro k;rw [he];exact (M.digits t m k).1
  · intro k;rw [he];exact (M.digits t m k).2

theorem address_nonneg (t : Kind R) (m : Mode) (w : W) :
    0 ≤ M.val.apply (coord (right X (role t)) (address B R X m)) w := by
  have h := M.tracked t m
  rw [coord_expand _ _ h.small,map_sum,Finset.sum_apply]
  apply sum_nonneg
  intro i _
  rw [map_smul,Pi.smul_apply,smul_eq_mul]
  exact mul_nonneg (by positivity) ((h.bits i).2 w).bounds.1

theorem shift_address {t : Kind R} {w : W} (h : M.Has w t) (b : Bool) :
    M.val.apply (coord (right X (role t)) (address B R X (.inl b))) w =
      M.addr t w + ↑b.toNat := by
  have he : coord (right X (role t)) (address B R X (.inl b)) =
      coord (right X (role t)) (fun i => address B R X (.inl false) i + b.toNat) := by
    funext v;cases v <;> simp [coord,address,tally]
  rw [he,coord_step,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    (show M.val.apply (right X (role t)) w = 1 from h),mul_one]
  rfl

theorem step {s t : Kind R} {v w : W} (hv : M.Has v s) (hw : M.Has w t)
    (he : Q.adj v w = 1) (b c : Bool)
    (hr : ∀ j k x y, kind x = s → kind y = t → T.net a (j,x) (k,y) ≠ 0 →
      j.val + b.toNat = k.val + c.toNat) :
    M.addr s v + ↑b.toNat = M.addr t w + ↑c.toNat := by
  rw [← M.shift_address hv, ← M.shift_address hw]
  apply (M.tracked s (.inl b)).match_coord (M.tracked t (.inl c)) (adj_binary Q) he hv hw
  rintro (x|⟨j,x⟩) (y|⟨k,y⟩) hx hy he' <;> simp at hx hy
  rw [Board.model,glue_adj_r,T.core_adj] at he'
  simp only [role,delta,ite_eq_left_iff,zero_ne_one,imp_false,not_not] at hx hy
  exact hr j k x y hx.symm hy.symm he'

theorem role_edge {s t : Kind R} {v w : W} (hv : M.Has v s) (hw : M.Has w t)
    (he : Q.adj v w = 1) :
    ∃ j k x y, kind x = s ∧ kind y = t ∧ T.net a (j,x) (k,y) ≠ 0 := by
  obtain ⟨x|⟨j,x⟩,y|⟨k,y⟩,hx,hy,hh⟩ :=
    (M.whole t).2.edge (M.whole s).1 (M.whole t).1 (adj_binary Q) he hv hw <;>
    simp at hx hy
  rw [Board.model,glue_adj_r,T.core_adj] at hh
  simp [role,delta] at hx hy
  exact ⟨j,k,x,y,hx.symm,hy.symm,hh⟩

end Comparison

end Cells
end ConnectedDS
