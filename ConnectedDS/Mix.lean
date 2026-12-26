module

public import ConnectedDS.ReadColumns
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

@[expose] def pair (p n : Label) := delta p + delta n

theorem pair_spin {p n} (h : Opp p n) : spin ⬝ᵥ pair p n = 0 := by
  rw [pair,dotProduct_add,dotProduct_comm spin,dotProduct_comm spin,delta_dot,delta_dot,h.1,h.2]
  norm_num

theorem pair_binary {p n} (h : Opp p n) (q : Label) : Binary (pair p n q) := by
  have hn : p ≠ n := fun e => by linarith [h.1,h.2,congrArg spin e]
  by_cases hp : p = q
  · subst q; simp [pair,delta,Ne.symm hn,Binary]
  · simp only [pair,Pi.add_apply,show delta p q = 0 by simp [delta,hp],zero_add]
    exact delta_binary _ _

theorem delta_expand {I : Type} [Fintype I] (f : I → ℝ) :
    f = ∑ i, f i • delta i := by
  funext j
  simp [delta]

variable {V W : Type}

@[expose] def mix (g : Label → V → ℝ) (f : Label → ℝ) := ∑ i, f i • g i
theorem mix_apply (g : Label → V → ℝ) (f : Label → ℝ) (v : V) :
    mix g f v = (fun i => g i v) ⬝ᵥ f := by
  simp [mix,dotProduct,mul_comm]
theorem mix_pair (g : Label → V → ℝ) (p n : Label) :
    mix g (pair p n) = g p + g n := by
  funext v
  rw [mix_apply,pair,dotProduct_add,dotProduct_comm _ (delta p),
    dotProduct_comm _ (delta n),delta_dot,delta_dot]
  rfl

variable [Fintype V] [Fintype W] {u : Mirror V W}
omit [Fintype V] [Fintype W] in
theorem mix_map (L : (V → ℝ) →ₗ[ℝ] W → ℝ) (g : Label → V → ℝ)
    (f : Label → ℝ) (j : W) :
    L (mix g f) j = (fun p => L (g p) j) ⬝ᵥ f := by
  rw [← mix_apply (fun p => L (g p)) f]
  simp only [mix,map_sum,map_smul]

theorem mix_pin (g : Label → V → ℝ) (j : W)
    (hp : ∀ p n, Opp p n → Binary (u.apply (g p + g n) j))
    (ht : Binary (u.apply (mix g 1) j)) :
    ∃ x : Label, ∀ f, spin ⬝ᵥ f = 0 →
      u.apply (mix g f) j = u.apply (mix g 1) j * f x := by
  have he : u.apply (mix g 1) j = ∑ p, u.apply (g p) j := by simp [mix]
  rw [he] at ht ⊢
  simp only [mix_map]
  exact pin _ (by simpa only [PairBinary,map_add,Pi.add_apply] using hp) ht

theorem pair_span (v : Label → ℝ) (h : ∀ p n, Opp p n → v p + v n = 0)
    (f : Label → ℝ) (hf : spin ⬝ᵥ f = 0) : v ⬝ᵥ f = 0 := by
  obtain ⟨q,hq⟩ := opposite lead
  rw [spin_lead] at hq
  have he : v = v lead • spin := by
    funext p; rw [Pi.smul_apply,smul_eq_mul]
    rcases spin_cases p with hp|hp
    · rw [hp,mul_one];linarith [h p q ⟨hp,hq⟩,h lead q ⟨spin_lead,hq⟩]
    · rw [hp];linarith [h lead p ⟨spin_lead,hp⟩]
  nth_rw 1 [he]
  rw [smul_dotProduct,hf,smul_zero]

theorem mix_carry {A : Matrix V V ℝ} {B : Matrix W W ℝ} (g : Label → V → ℝ)
    (hp : ∀ p n, Opp p n → u.Carries A B (g p + g n))
    (f : Label → ℝ) (hf : spin ⬝ᵥ f = 0) :
    u.Carries A B (mix g f) := by
  let L := u.apply.comp A.mulVecLin - B.mulVecLin.comp u.apply
  suffices L (mix g f) = 0 from sub_eq_zero.mp this
  funext j
  rw [mix_map]
  apply pair_span _ _ f hf
  intro p n ho
  have e : L (g p + g n) = 0 := sub_eq_zero.mpr (hp p n ho)
  rw [map_add] at e
  exact congrFun e j

end Cells
end ConnectedDS
