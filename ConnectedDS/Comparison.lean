module

public import ConnectedDS.Stamps
public import ConnectedDS.Glue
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

@[expose] def Board.model (T : Board B R K L D) (a : Fin B → L) (P : Marked X K) (d : ℕ) :=
  glue P (T.core a) (T.aux a d)

omit [Fintype R] [Fintype X] in
theorem Board.model_col (T : Board B R K L D) (a : Fin B → L) (P : Marked X K)
    (c : Code R D d) :
    (T.model a P d).cols.col (.inr c) = right X (T.ink a d c) := by
  rw [model,glue_col_r]
  congr 1;funext j;exact (T.ink_binary a c j).ind

structure Comparison (T : Board B R K L D) (a : Fin B → L) (P : Marked X K) (d : ℕ)
    (Q : Marked W (K ⊕ Code R D d)) extends Transport (T.model a P d) Q where
  small : B < 2^d

namespace Comparison
variable (M : Comparison T a P d Q)

@[expose] def probe := M.val.apply.comp (right X (I := Site B R))

theorem mark (c : Code R D d) : M.probe (T.ink a d c) = Q.cols.col (.inr c) := by
  rw [← M.property,T.model_col];rfl

theorem exterior (k : K) :
    M.val.apply (left (Site B R) (P.cols.col k)) = Q.cols.col (.inl k) := by
  rw [← glue_col_l P (T.core a) (T.aux a d)]
  exact M.property _

@[expose] def Observed (f : Site B R → ℝ) :=
  M.val.Reads (right X f) ∧ M.val.Carries (T.model a P d).adj Q.adj (right X f)

theorem obs (c : Code R D d) : M.Observed (T.ink a d c) := by
  rw [Observed,← T.model_col]
  exact ⟨M.toTransport.reads _,M.toTransport.carries _⟩

theorem whole (t : Kind R) : M.Observed (role t) := M.obs (.inl t)
theorem part (e : Zone) (t : Kind R) : M.Observed (zone e t) := M.obs (.inr (.inl (e,t)))
theorem digits (t : Kind R) (m : Mode) (k : Fin d) : M.Observed (stamp t m k.val) :=
  M.obs (.inr (.inr (.inl (t,m,k))))
theorem pairs (e : Zone) (r : R) {p n : Label} (h : Opp p n) :
    M.Observed (slice e r (pair p n)) := by
  have hh := M.obs (.inr (.inr (.inr (.inl (e,r,p,n)))))
  rw [Board.ink,ite_eq_left h] at hh
  exact hh
theorem signals (i : Axis) (l : D) : M.Observed (chooseSide i (T.bitval a l)) :=
  M.obs (.inr (.inr (.inr (.inr (.inl (i,l))))))
theorem halves (i : Axis) (l : D) (r : R) : M.Observed (halfChoice i (T.bitval a l) r) :=
  M.obs (.inr (.inr (.inr (.inr (.inr (.inl (i,l,r)))))))
theorem joints (l g : D) (b : Bool) : M.Observed (chooseSide 0 (T.joint a l g b)) :=
  M.obs (.inr (.inr (.inr (.inr (.inr (.inr (l,g,b)))))))

theorem probe_sum {f : Site B R → ℝ} (h : M.Observed f) :
    ∑ w, M.probe f w = ∑ x, f x := h.1.size.trans (right_sum f)

theorem probe_binary {f : Site B R → ℝ} (h : M.Observed f) (w : W) :
    Binary (M.probe f w) := h.1.2 w

end Comparison

end Cells
end ConnectedDS
