module

public import ConnectedDS.Tracked
public import ConnectedDS.ViewTransfer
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

theorem zone_sub {t : Kind R} {w : W} {e : Zone}
    (h : M.probe (zone e t) w = 1) : M.Has w t :=
  M.sub (M.part e t) (M.whole t)
    (by intro i hi;rcases role_binary t i with g|g; · simp [zone,g] at hi
        exact g) w h

theorem zone_end {t : Kind R} {w : W} {e : Bool}
    (h : M.probe (zone (some e) t) w = 1) :
    ∃ j : Fin B, endAt e j ∧ M.addr t w = ↑j.val := by
  obtain ⟨⟨j,z⟩,hh⟩ := M.witness (M.part _ _) w h
  have he : endAt e j := by
    apply (region_end T.many _ _).mp
    by_contra hc
    simp [zone,delta,Ne.symm hc] at hh
  refine ⟨j,he,?_⟩
  apply (M.tracked t (.inl false)).constant (M.part (some e) t).1 _ (M.zone_sub h) h
  rintro (x|⟨k,t'⟩) hk
  · simp at hk
  · have hg : endAt e k := by
      apply (region_end T.many _ _).mp
      by_contra hc
      simp [zone,delta,Ne.symm hc] at hk
    rw [end_inj hg he]
    simp [address,tally]

omit [Fintype X] [Fintype R] in
theorem initial_id (T : Board B R K L D) (t : Kind R) :
    coord (right X (role t)) (address B R X (.inl false)) + right X (zone (some false) t) =
    coord (right X (role t)) (address B R X (.inr false)) + right X (role t) := by
  funext v
  rcases v with x|⟨j,z⟩
  · simp [coord]
  · simp only [Pi.add_apply,coord,right_r,zone,address,Sum.elim_inr,tally,
      Bool.toNat_false,add_zero,delta,show some false = region j ↔ endAt false j from eq_comm.trans (region_end T.many j false)]
    by_cases h : j.val = 0
    · simp [endAt,h]
    · have hj : (↑(j.val - 1) : ℝ) = ↑j.val-1 := by rw [Nat.cast_sub (by omega)];simp
      simp [endAt,h,hj]; ring

omit [Fintype X] [Fintype R] in
theorem final_id (T : Board B R K L D) (t : Kind R) :
    coord (right X (role t)) (address B R X (.inl false)) +
      coord (right X (role t)) (address B R X (.inr true)) + (2:ℝ) • right X (role t) =
    (B:ℝ) • right X (role t) + right X (zone (some true) t) := by
  funext v
  rcases v with x|⟨j,z⟩
  · simp [coord]
  · simp only [Pi.add_apply,coord,right_r,zone,address,Sum.elim_inr,tally,
      Bool.toNat_false,add_zero,delta,show some true = region j ↔ endAt true j from eq_comm.trans (region_end T.many j true),
      Pi.smul_apply,smul_eq_mul]
    by_cases h : j.val+1 = B
    · have hh : (j.val:ℝ)+1 = B := by exact_mod_cast h
      have hx : B-j.val-2=0 := by omega
      simp [endAt,h,hx]
      rw [← hh]
      ring
    · have hj : (↑(B-j.val-2) : ℝ) = ↑B-↑j.val-2 := by
        rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)];simp
      simp [endAt,h,hj];ring

theorem end_zone {t : Kind R} {w : W} (h : M.Has w t)
    {j : Fin B} (hj : M.addr t w = j.val) (e : Bool) :
    M.probe (zone (some e) t) w = 1 ↔ endAt e j := by
  constructor
  · intro hx
    obtain ⟨k,hk,hc⟩ := M.zone_end hx
    have : j = k := Fin.ext (Nat.cast_injective (hj.symm.trans hc))
    rwa [this]
  intro he
  rcases M.probe_binary (M.part (some e) t) w with hs|hs
  · exfalso
    change M.val.apply (right X (role t)) w = 1 at h
    change M.val.apply (right X _) w = 0 at hs
    unfold addr at hj
    cases e
    · have hh := congrFun (congrArg M.val.apply (initial_id (X := X) T t)) w
      simp only [map_add,Pi.add_apply,hj,h,hs] at hh
      simp [endAt] at he
      rw [he,Nat.cast_zero] at hh
      linarith [M.address_nonneg t (.inr false) w]
    · have hh := congrFun (congrArg M.val.apply (final_id (X := X) T t)) w
      simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hj,h,hs] at hh
      simp [endAt] at he
      have h' : (j.val:ℝ)+1 = B := by exact_mod_cast he
      linarith [M.address_nonneg t (.inr true) w]
  · exact hs

end Comparison

end Cells
end ConnectedDS
