module

public import ConnectedDS.Batch
public import ConnectedDS.TrialPlan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Module
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Input
open Chance Walks Krylov
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] {r l : ℕ}
  {G : SimpleGraph I} {σ τ : Toss I r} {t : F} {x : Vertex I r → F}

abbrev Choice (I : Type) (r : ℕ) := Site I r → Bool
@[expose] def pad (y : Choice I r) : Vertex I r → ℤ
  | .inl i => bits ℤ y i
  | .inr _ => 0

omit [DecidableEq I] in
theorem pad_dot (y : Choice I r) (x : Vertex I r → F) :
    liftV F (pad y) ⬝ᵥ x = bits F y ⬝ᵥ (x ∘ Sum.inl) := by
  simp [dotProduct,Fintype.sum_sum_type,liftV,pad,bits,digit]

omit [Fintype I] [DecidableEq I] in
theorem pad_bound (y : Choice I r) (i : Vertex I r) : |(pad y i : ℝ)| ≤ 1 := by
  cases i with
  | inl i => simp [pad,bits,digit];split <;> norm_num
  | inr i => simp [pad]

variable {S : Finset (Fin r)} {K k : ℕ} {A : Finset (Choice I r)}

@[expose] def hidden (G : SimpleGraph I) (σ : Toss I r) (c : Mode)
    (A : Finset (Choice I r)) := left (X G σ) c.2 (A.image pad)

theorem hidden_bound (G : SimpleGraph I) (σ : Toss I r) (c : Mode)
    (A : Finset (Choice I r)) : hidden G σ c A ≤ height G σ r c := by
  rw [height,level,final_space]
  exact left_mono _ _ (empty_subset _)

theorem mark_stays (hx : x ∈ invisible (X G σ) t (A.image pad)) :
    prob (fun y => left (X G σ) t (A.image pad) ≤
        left (X G σ) t ((insert y A).image pad)) ≤ Chance.atom (x ∘ Sum.inl) univ 0 := by
  rw [atom_prob]
  apply prob_mono
  intro y hy
  rw [← dot_bits,← pad_dot]
  rw [image_insert] at hy
  exact by_contra fun hn => not_lt_of_ge hy (drop hx hn)

theorem Good.falling (h : Good G σ S K) (hu : Border.Units (G.adjMatrix ℤ))
    (hk : k ≤ K) (c : Mode) (hc : Quick k c) : Falling k (hidden G σ c) := by
  constructor
  · intro A y
    exact left_mono _ _ (image_mono _ (subset_insert _ _))
  intro A ha
  obtain ⟨x,hx,hn⟩ := left_pos.mp ha
  have he : x ∈ space G σ c.2 r := by
    rw [final_space]
    exact ⟨hx.1,by simp⟩
  have hr := rate_four k
  have hp : 0 < rate k := by linarith
  unfold hidden
  apply (mul_le_mul_of_nonneg_left (mark_stays hx) hp.le).trans
  rcases hc with rfl | hc
  · have hv : x ∘ Sum.inl ≠ 0 := fun hh => hn ((equations.mp he).eq_zero hh)
    have hl := half_atom hv
    rw [show rate 0 = 4 by norm_num [rate]]
    linarith
  apply (mul_le_mul_of_nonneg_left (h.1.atom hu (fun j _ => j.isLt) hk c hc x he hn) hp.le).trans
  field_simp
  linarith

end Input
end ConnectedDS
