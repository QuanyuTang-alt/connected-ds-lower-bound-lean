module

public import ConnectedDS.OffSheet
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

theorem find_edge {v : W} {f : Site B R → ℝ} (hf : M.Observed f)
    (he : (Q.adj *ᵥ M.probe f) v ≠ 0) :
    ∃ w, Q.adj v w = 1 ∧ M.probe f w = 1 := by
  by_contra! hn
  apply he
  apply sum_eq_zero
  intro w _
  change Q.adj v w * M.probe f w = 0
  rcases adj_binary Q v w with e|e
  · rw [e,zero_mul]
  · rw [(M.probe_binary hf w).resolve_right (hn w e),mul_zero]

theorem positive_edge {v w : W} {t : Kind R} (he : Q.adj v w = 1) (ht : M.Has w t) :
    (Q.adj *ᵥ M.probe (role t)) v ≠ 0 := by
  intro hz
  have hn := fun i (_ : i ∈ univ) =>
    mul_nonneg (adj_binary Q v i).bounds.1 (M.probe_binary (M.whole t) i).bounds.1
  have hh := (sum_eq_zero_iff_of_nonneg hn).mp hz w (mem_univ _)
  rw [he,(show M.probe (role t) w = 1 from ht),mul_one] at hh
  exact one_ne_zero hh

theorem solo_step {v w : W} {s t : Solo} (hv : M.Has v (.inl s)) (hw : M.Has w (.inl t))
    (he : Q.adj v w = 1) (b c : Bool)
    (h : ∀ j k : Fin B, road s t j k ≠ 0 → j.val+b.toNat = k.val+c.toNat) :
    M.addr (.inl s) v + ↑b.toNat = M.addr (.inl t) w + ↑c.toNat := by
  apply M.step hv hw he b c
  rintro j k (z|x) (u|y) hs ht <;> simp [kind] at hs ht
  subst z u
  exact h j k

theorem cell_step {v w : W} {s : Solo} {r : R} (hv : M.Has v (.inl s)) (hw : M.Has w (.inr r))
    (he : Q.adj v w = 1) : M.addr (.inl s) v = M.addr (.inr r) w := by
  suffices M.addr (.inl s) v + ↑false.toNat = M.addr (.inr r) w + ↑false.toNat by
    simpa using this
  apply M.step hv hw he
  rintro j k (z|⟨t,p⟩) (u|⟨r',q⟩) hs ht <;> simp [kind] at hs ht
  intro hh;by_cases h : j = k
  · rw [h]
  · simp [Board.net,Board.wire,delta,h] at hh

theorem solo_reach {j : Fin B} {s : Solo} {v : W} (hv : M.Located v j (.inl s))
    (t : Solo) (k : Fin B) (h : road s t j k = 1) :
    ∃ w, M.Located w k (.inl t) := by
  have hne : (Q.adj *ᵥ M.probe (role (.inl t))) v ≠ 0 := by
    rw [M.pull_solo hv,T.whole_top]
    intro hz
    have hq := (sum_eq_zero_iff_of_nonneg (fun x _ => (road_binary s t j x).bounds.1)).mp hz k (mem_univ _)
    exact one_ne_zero (h.symm.trans hq)
  obtain ⟨w,he,hw⟩ := M.find_edge (M.whole _) hne
  obtain ⟨b,c,hbc⟩ := road_step (B := B) s t
  have h' := M.solo_step (s := s) (t := t) hv.has hw he b c hbc
  have hs : M.addr (.inl s) v = j.val := hv.whereAt
  rw [hs] at h'
  have hg : (j.val:ℝ)+↑b.toNat = (k.val:ℝ)+↑c.toNat := by
    exact_mod_cast hbc j k (h ▸ one_ne_zero)
  exact ⟨w,M.locate_solo hw (by linarith)⟩

end Comparison

end Cells
end ConnectedDS
