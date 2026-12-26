module

public import ConnectedDS.Decay
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Module Function
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Input
open Chance Walks Krylov
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] {r l : ℕ}
  {G : SimpleGraph I} {σ τ : Toss I r} {t : F} {x : Vertex I r → F}

variable {J D : Type} [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D] [Nonempty D]
  {k b n d : ℕ} {w : Finset D → ℕ}

structure Falling (k : ℕ) (w : Finset D → ℕ) : Prop where
  mono : ∀ S y, w (insert y S) ≤ w S
  step : ∀ S, 0 < w S → rate k * prob (fun y => w S ≤ w (insert y S)) ≤ 2

theorem Falling.run (h : Falling k w) (A : Finset D) (T : Finset J) :
    rate k ^ T.card * mean (fun x : J → D => remain k (w (T.image x ∪ A))) ≤
      3^T.card * remain k (w A) := by
  have hr := rate_four k
  induction T using Finset.induction_on with
  | empty => simp
  | @insert j T hj ih =>
    let f (x : J → D) := remain k (w ((insert j T).image x ∪ A))
    have he (x : J → D) (y : D) : f (update x j y) =
        remain k (w (insert y (T.image x ∪ A))) := by
      have hi : T.image (update x j y) = T.image x :=
        image_congr (fun i hi => update_of_ne (show i ≠ j from by rintro rfl;contradiction) _ _)
      unfold f
      rw [image_insert,hi,update_self,insert_union]
    have hm (x : J → D) : rate k * mean (fun y => f (update x j y)) ≤
        3*remain k (w (T.image x ∪ A)) := by
      simp_rw [he]
      exact mean_remain (h.mono _) (h.step _)
    have hh := mean_mono hm
    rw [mean_mul,← mean_update j f,mean_mul] at hh
    rw [card_insert_of_notMem hj,pow_succ,mul_assoc]
    apply (mul_le_mul_of_nonneg_left hh (show 0 ≤ rate k ^ T.card by positivity)).trans
    rw [mul_left_comm,pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (by norm_num)

theorem Falling.rare (h : Falling k w) (A : Finset D) (hd : w A ≤ d)
    (hb : (k+2)*d+n ≤ (k+1)*b) :
    Rare (fun x : Fin (4*b) → D => 0 < w (univ.image x ∪ A)) n := by
  have hr := rate_four k
  have hh := h.run A (univ : Finset (Fin (4*b)))
  rw [card_univ,Fintype.card_fin] at hh
  apply rare_decay (d := d) (k := k) (b := b) _ hb
  have hm := mean_mono (fun x : Fin (4*b) → D => remain_flag k (w (univ.image x ∪ A)))
  apply (mul_le_mul_of_nonneg_left hm (show 0 ≤ rate k ^ (4*b) by positivity)).trans
  apply hh.trans
  exact mul_le_mul_of_nonneg_left ((remain_le _ _).trans
    (pow_le_pow_right₀ (by linarith) hd)) (by positivity)

omit [DecidableEq I] in
theorem half_atom {v : I → F} (hv : v ≠ 0) : Chance.atom v univ 0 ≤ 1/2 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  apply atom_mono v (s := {i}) (subset_univ _)
  intro a
  have he := mass_le v ∅ ({a,a-v i} : Finset F)
  rw [sum_pair (show a ≠ a-v i by intro h;apply hi;exact sub_eq_self.mp h.symm)] at he
  apply (atom_add v (s := ∅) (i := i) (notMem_empty _) a).le.trans
  exact div_le_div_of_nonneg_right he (by norm_num)

end Input
end ConnectedDS
