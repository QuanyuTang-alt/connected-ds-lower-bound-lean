module

public import ConnectedDS.AllHubs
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

omit [Fintype R] in
theorem flat_static (r : R) {f : Label → ℝ} (h : spin ⬝ᵥ f = 0) :
    Static (flat (B := B) r f) := by
  constructor
  · intro j s
    by_cases hr : r = s
    · simp only [flat,slab,sheet,delta,hr,ite_true,one_mul,Pi.one_apply];exact h
    · simp [flat,slab,sheet,delta,hr]
  · rintro j k _ (z|⟨s,p⟩) <;> rfl

theorem cell_test {w v : W} {j : Fin B} {r : R} {z : Solo}
    (h : M.Located v j (.inl z)) (he : Q.adj v w = 1) (hw : M.Has w (.inr r)) :
    ∃ p : Label, M.Located w j (.inr (r,p)) ∧ joiner z p = 1 := by
  have hj : M.addr (.inr r) w = j.val :=
    (M.cell_step (s := z) h.has hw he).symm.trans h.whereAt
  obtain ⟨p,hp⟩ := M.locate_cell hw hj
  have hh := M.positive_edge (v := w) (w := v) (t := .inl z)
    (by rw [adj_flip,he]) h.has
  rw [M.pull_solo hp,T.whole_cell] at hh
  exact ⟨p,hp,(joiner_binary z p).resolve_left hh⟩

theorem all_cells (j : Fin B) (r : R) (p : Label) : ∃ w, M.Located w j (.inr (r,p)) := by
  obtain ⟨q,hq⟩ := opposite p
  have hd : ∃ i, bit q i ≠ bit p i := by
    by_contra! hn; have := bit_inj hn
    rw [this] at hq
    rcases spin_cases p with h|h <;> linarith
  obtain ⟨i,hi⟩ := hd
  let f := pair p q
  let z := side i (bit p i)
  have hz : joiner z p = 1 := ind_true rfl
  have hz' : joiner z q = 0 := ind_false hi
  have hf : spin ⬝ᵥ f = 0 := by
    rw [show f = delta p + delta q from rfl,dotProduct_add,dotProduct_comm spin,
      dotProduct_comm spin,delta_dot,delta_dot,hq,add_neg_cancel]
  obtain ⟨v,hv⟩ := M.all_solos j z
  have hm := M.solo_flat hv r hf
  rw [show f = delta p + delta q from rfl,dotProduct_add,dotProduct_comm (joiner z),
    dotProduct_comm (joiner z),delta_dot,delta_dot,hz,hz',add_zero] at hm
  have hn : (Q.adj *ᵥ M.probe (flat r f)) v ≠ 0 := fun e => one_ne_zero (hm.symm.trans e)
  by_contra! hh
  apply hn
  apply sum_eq_zero
  intro w _
  change Q.adj v w * M.probe (flat r f) w = 0
  rcases adj_binary Q v w with he|he
  · rw [he,zero_mul]
  by_cases hw : M.Has w (.inr r)
  · obtain ⟨t,ht,hz''⟩ := M.cell_test hv he hw
    have hp : p ≠ t := fun e => hh w (by rw [e];exact ht)
    have hq' : q ≠ t := fun e => zero_ne_one (hz'.symm.trans (by rw [e];exact hz''))
    rw [ht.view _ (flat_static r hf)]
    simp [flat,slab,sheet,f,pair,delta,hp,hq']
  · rw [M.off_flat hw hf,mul_zero]

theorem all_nodes (x : Site B R) : ∃ w, M.Located w x.1 x.2 := by
  rcases x with ⟨j,z|⟨r,p⟩⟩
  · exact M.all_solos j z
  · exact M.all_cells j r p

end Comparison

end Cells
end ConnectedDS
