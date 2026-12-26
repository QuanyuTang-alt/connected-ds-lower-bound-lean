module

public import ConnectedDS.EndCert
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

theorem zone_at {t : Kind R} {w : W} (h : M.Has w t)
    {j : Fin B} (hj : M.addr t w = j.val) (e : Zone) :
    M.probe (zone e t) w = delta e (region j) := by
  have hh (b : Bool) : M.probe (zone (some b) t) w = delta (some b) (region j) := by
    have ht := M.end_zone h hj b
    rw [← region_end T.many] at ht
    by_cases he : region j = some b
    · simp [ht.mpr he,he,delta]
    · rw [(M.probe_binary (M.part _ _) _).resolve_right (mt ht.mp he)]
      simp [delta,Ne.symm he]
  cases e
  · unfold Has at h
    rw [role_decomp,map_sum,Finset.sum_apply,Fintype.sum_option,Fintype.sum_bool,hh,hh] at h
    cases hg : region j with
    | none => simp [delta,hg] at h ⊢; exact h
    | some b => cases b <;> norm_num [delta,hg] at h ⊢ <;> linarith
  · exact hh _

theorem one_kind {s t : Kind R} {w : W} (h : M.Has w s) (g : M.Has w t) : s = t := by
  obtain ⟨v|v,hs,ht⟩ := (M.whole s).1.hit (M.whole t).1 w h g
  · simp at hs
  · simp [role,delta] at hs ht;exact hs.trans ht.symm

theorem absent_zone {w : W} {t : Kind R} (h : ¬ M.Has w t) (e : Zone) :
    M.probe (zone e t) w = 0 :=
  (M.probe_binary (M.part e t) w).resolve_right (mt (M.zone_sub (e := e)) h)

theorem any_zone {t : Kind R} {w : W} (h : M.Has w t)
    {j : Fin B} (hj : M.addr t w = j.val) (e : Zone) (s : Kind R) :
    M.probe (zone e s) w = delta s t * delta e (region j) := by
  by_cases he : s = t
  · subst s;rw [M.zone_at h hj];simp [delta]
  · rw [M.absent_zone (fun g => he (M.one_kind g h))]
    simp [delta,he]

theorem absent_slice {w : W} {e : Zone} {r : R} (h : M.probe (zone e (.inr r)) w = 0)
    {f : Label → ℝ} (hf : spin ⬝ᵥ f = 0) : M.probe (slice e r f) w = 0 := by
  obtain ⟨p,hp⟩ := M.pin_slice e r w
  rw [hp f hf,h,zero_mul]

@[expose] def Outside (w : W) := ∀ t, ¬ M.Has w t

theorem outside_static {w : W} (h : M.Outside w) {f : Site B R → ℝ} (hf : Static f) :
    M.probe f w = 0 := by
  obtain ⟨g,hg,he⟩ := static_decomp hf
  rw [he,map_sum,Finset.sum_apply]
  apply sum_eq_zero
  intro e _
  rw [map_add,Pi.add_apply,map_sum,map_sum,Finset.sum_apply,Finset.sum_apply]
  refine add_eq_zero_iff_neg_eq.mpr ?_
  have hz : ∀ z, M.probe (g e (.inl z) • zone e (.inl z)) w = 0 := by
    intro z; rw [map_smul,Pi.smul_apply,M.absent_zone (h _),smul_zero]
  simp only [hz,sum_const_zero,neg_zero]
  exact (sum_eq_zero (fun r _ => M.absent_slice (M.absent_zone (h _) _) (hg e r))).symm

end Comparison

end Cells
end ConnectedDS
