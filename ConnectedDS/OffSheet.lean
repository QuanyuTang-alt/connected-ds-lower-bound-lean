module

public import ConnectedDS.Pull
public import ConnectedDS.CellExpansion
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

theorem off_flat {w : W} {r : R} (h : ¬M.Has w (.inr r)) {f : Label → ℝ}
    (hf : spin ⬝ᵥ f = 0) : M.probe (flat r f) w = 0 := by
  rw [flat_decomp,map_sum,Finset.sum_apply]
  exact sum_eq_zero (fun e _ => M.absent_slice (M.absent_zone h e) hf)

theorem off_half {w : W} {r : R} (h : ¬M.Has w (.inr r)) (i : Axis) (l : D) :
    M.probe (halfChoice i (T.bitval a l) r) w = 0 := by
  apply (M.probe_binary (M.halves i l r) w).resolve_right
  intro he
  apply h
  apply M.sub (M.halves i l r) (M.whole (.inr r)) _ w he
  rintro ⟨j,z|⟨s,p⟩⟩ hh
  · simp [halfChoice,sheet] at hh
  · by_cases h' : r = s
    · simp [role,kind,h',delta]
    · simp [halfChoice,sheet,delta,h'] at hh

theorem off_wave {w : W} {r : R} (h : ¬M.Has w (.inr r)) (l : D) (i : Axis) :
    M.probe (slab r (T.bitval a l) (wave i)) w = 0 := by
  have hh := M.off_half h i l
  rw [half_decomp,map_add,Pi.add_apply,M.off_flat h (by rw [dotProduct_comm,half_spin]),zero_add] at hh
  exact hh

@[expose] def seeing (w : W) : (Site B R → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj w).comp M.probe

theorem solo_flat {w : W} {j : Fin B} {z : Solo} (h : M.Located w j (.inl z))
    (r : R) {f : Label → ℝ} (hf : spin ⬝ᵥ f = 0) :
    (Q.adj *ᵥ M.probe (flat r f)) w = joiner z ⬝ᵥ f := by
  rw [M.pull_flat r hf,Pi.add_apply,Pi.smul_apply,M.outside_zero h.has,
    smul_zero,zero_add,← T.flat_top a j z r]
  apply T.compare_expansion (U := M.seeing w) (V := LinearMap.proj (j,(Sum.inl z : Node R)))
    h.view _ r hf
  intro s l i
  exact M.off_wave (fun hx => by have hn := M.one_kind hx h.has; simp [kind] at hn) l i

theorem outside_flat {w : W} (h : M.Outside w)
    (r : R) {f : Label → ℝ} (hf : spin ⬝ᵥ f = 0) :
    (Q.adj *ᵥ M.probe (flat r f)) w = f lead * M.outsideMark r w := by
  rw [M.pull_flat r hf,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  suffices M.probe (T.net a *ᵥ flat r f) w = 0 by rw [this,add_zero]
  exact T.compare_expansion (a := a) (b := a) (U := M.seeing w) (V := 0)
    (fun _ => M.outside_static h) (fun s l i => M.off_wave (h _) l i) r hf

theorem solo_role {w : W} {j : Fin B} {z : Solo} (h : M.Located w j (.inl z)) (r : R) :
    (Q.adj *ᵥ M.probe (role (.inr r))) w = ∑ p, joiner z p := by
  rw [role_flat,M.solo_flat h r (by simp [dotProduct,spin_sum])]
  simp [dotProduct]

end Comparison

end Cells
end ConnectedDS
