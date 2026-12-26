module

public import ConnectedDS.Precision
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Real
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Reader

set_option linter.unusedSectionVars false

variable {V J I : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  [Fintype I] [DecidableEq I]

variable {M : Matrix V V ℝ}

variable {U H : Type} [Fintype U] [DecidableEq U] [Fintype H] [DecidableEq H]
    {s : H → ℕ} {B : Matrix U U ℝ} {A : Matrix U H ℝ}

variable {P ρ n : ℝ} {o : I} {w : H → I} {p : H → ℕ} {D : Frame (plug s B A) I}

variable {T R g η t : ℝ} {α : H → ℝ} {f : H → U} {l : H}

theorem close_nat {a b : ℕ} (ha : |t - (a+1:ℝ)| ≤ ρ)
    (hb : |t - (b+1:ℝ)| ≤ ρ) (hr : ρ ≤ 1/100) : a = b := by
  have h1 := abs_le.mp ha
  have h2 := abs_le.mp hb
  rcases lt_trichotomy a b with h|h|h
  · have h3 : (a:ℝ)+1 ≤ b := by exact_mod_cast h
    linarith
  · exact h
  · have h3 : (b:ℝ)+1 ≤ a := by exact_mod_cast h
    linarith

namespace Samples
variable (b : Samples p α n T P ρ) (c : Precision p n T P R g ρ η)
include b c

theorem two (i : H) : |α i - p i| ≤ 2 := by
  rw [abs_le]
  have hh := abs_le.mp (b.fine i)
  constructor <;> linarith [c.tiny]

theorem within (i : H) : |α i - p i| ≤ g := (b.two c i).trans (by
  linarith [c.enough,Nat.cast_nonneg (α := ℝ) (Fintype.card H)])

theorem slot (i : H) : Slot p i (α i) η := c.true_slot (b.mid i) (b.within c i)

theorem estimates (r : Residual B n T) (he : ∀ i, EigenAt (join p B f) (α i)) (i : H) :
    |weight (α i) (p i) + rest p f i (α i) (f i) - 1| ≤ 4*(10*n/P^2) :=
  (safe_slot c (b.mid i) r (he i) (b.slot c i)).2

theorem exact_sizes (C : Located M U α n T P) (he : ∀ i, EigenAt M (α i)) : C.s = p := by
  have hs (i : H) : |(C.s i:ℝ)-p i| ≤ g := by
    have h1 := abs_le.mp (C.close i)
    have h2 := abs_le.mp (b.two c i)
    rw [abs_le];constructor <;> linarith [c.enough,Nat.cast_nonneg (α := ℝ) (Fintype.card H)]
  funext i
  have ht := (he i).pull C.e C.form
  have hq := (safe_slot c (b.mid i) C.residual ht (c.slot (b.mid i) (b.within c i) hs)).1
  exact close_nat hq (b.fine i) c.tiny

theorem exact_form (C : Located M U α n T P) (he : ∀ i, EigenAt M (α i)) :
    ∃ B : Matrix U U ℝ, Nonempty (Residual B n T) ∧
      ∃ f : H → U, ∃ e : Space U p ≃ V, M.submatrix e e = join p B f := by
  have he' := b.exact_sizes c C he
  refine ⟨C.B,⟨C.residual⟩,C.f,?_⟩
  have hh : ∃ e : Space U C.s ≃ V, M.submatrix e e = join C.s C.B C.f := ⟨C.e,C.form⟩
  rwa [he'] at hh

end Samples

end Reader
end ConnectedDS
