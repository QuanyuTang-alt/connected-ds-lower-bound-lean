module

public import ConnectedDS.RestoreArm
public import ConnectedDS.Assigned
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Reader

namespace Arms

set_option linter.unusedSectionVars false

open Border

variable {V W U K : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K]

variable {A B : Matrix V V ℤ} {Z Y : Matrix V K ℤ}

@[expose] def realM (A : Matrix V V ℤ) := A.map (Int.castRingHom ℝ)
@[expose] def raise (A : Matrix V V ℤ) := 1 + realM A

theorem raise_eq (A : Matrix V V ℤ) : raise A = realM (1 + A) := by
  ext i j
  simp [raise,realM,Matrix.one_apply]

theorem raise_apply (A : Matrix V V ℤ) (i j : V) :
    raise A i j = (if i=j then 1 else 0) + (A i j:ℝ) := by
  rw [raise,Matrix.add_apply,Matrix.one_apply];rfl

theorem raise_inj : Function.Injective (raise (V := V)) := by
  intro A B he
  have hh : realM A = realM B := add_left_cancel he
  ext i j
  apply Int.cast_injective (α := ℝ)
  exact congrArg (fun M : Matrix V V ℝ => M i j) hh

theorem raise_binary (ha : Adjacency A) : Reader.Binary (raise A) := by
  constructor
  · intro i; simp [raise_apply,ha.diag]
  · intro i j
    have he : A i j = A j i := congrArg (fun N : Matrix V V ℤ => N j i) ha.symm
    rw [raise_apply,raise_apply,he]
    simp [eq_comm]
  intro i j
  by_cases he : i=j
  · subst j; simp [raise_apply,ha.diag]
  rcases ha.bits i j with hi|hi <;> simp [raise_apply,he,hi]

theorem lower_binary {M : Matrix V V ℝ} (h : Reader.Binary M) :
    ∃ A : Matrix V V ℤ, Adjacency A ∧ M = raise A := by
  let A : Matrix V V ℤ := of fun i j => if i ≠ j ∧ M i j = 1 then 1 else 0
  refine ⟨A,⟨fun i j => ?_,?_,by intro i;simp [A]⟩,?_⟩
  · unfold A;rw [of_apply];split <;> simp [Bit]
  · ext i j
    simp only [A,transpose_apply,of_apply]
    rw [h.symm j i]
    simp [ne_comm]
  ext i j
  by_cases hi : i=j
  · subst j;simp [raise_apply,h.diag,A]
  rcases h.bit i j with he|he <;> simp [raise_apply,A,hi,he]

theorem raise_pull (A : Matrix V V ℤ) (f : W → V) (h : Function.Injective f) :
    (raise A).submatrix f f = raise (A.submatrix f f) := by
  ext i j
  simp [raise_apply,h.eq_iff]

theorem raise_pow (A : Matrix V V ℤ) (k : ℕ) (i j : V) :
    (raise A ^ k) i j = (((1+A)^k) i j : ℝ) := by
  rw [raise_eq,realM,← Matrix.map_pow];rfl

end Arms

end Reader
end ConnectedDS
