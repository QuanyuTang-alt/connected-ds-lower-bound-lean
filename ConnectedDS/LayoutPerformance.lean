module

public import ConnectedDS.StackPerformance
public import ConnectedDS.LayoutOutput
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

variable {B d g : ℕ} {I R C K : Type}

namespace Layout

variable {J : Type} [DecidableEq R] [DecidableEq C] [DecidableEq J] [DecidableEq K]
  [Fintype R] [Fintype C] [Fintype J]

@[expose] def splitLevels (B : ℕ) (R C : Type) :
    WithPaths (Position B (R ⊕ C)) ≃ WithPaths (Position B R) ⊕ WithPaths (Position B C) where
  toFun
    | .inl (.inl (j,.inl r)) => .inl (.inl (.inl (j,r)))
    | .inl (.inl (j,.inr c)) => .inr (.inl (.inl (j,c)))
    | .inl (.inr (j,.inl r)) => .inl (.inl (.inr (j,r)))
    | .inl (.inr (j,.inr c)) => .inr (.inl (.inr (j,c)))
    | .inr (j,.inl r) => .inl (.inr (j,r))
    | .inr (j,.inr c) => .inr (.inr (j,c))
  invFun
    | .inl (.inl (.inl (j,r))) => .inl (.inl (j,.inl r))
    | .inr (.inl (.inl (j,c))) => .inl (.inl (j,.inr c))
    | .inl (.inl (.inr (j,r))) => .inl (.inr (j,.inl r))
    | .inr (.inl (.inr (j,c))) => .inl (.inr (j,.inr c))
    | .inl (.inr (j,r)) => .inr (j,.inl r)
    | .inr (.inr (j,c)) => .inr (j,.inr c)
  left_inv := by rintro ((⟨j,r|c⟩|⟨j,r|c⟩)|⟨j,r|c⟩) <;> rfl
  right_inv := by rintro (((x|x)|x)|((x|x)|x)) <;> rfl

@[expose] def splitPile (B : ℕ) (J R : Type) :
    WithPaths (Position B (J × R)) ≃ WithPaths (Position B R) × J where
  toFun
    | .inl (.inl (j,i,r)) => (.inl (.inl (j,r)),i)
    | .inl (.inr (j,i,r)) => (.inl (.inr (j,r)),i)
    | .inr (j,i,r) => (.inr (j,r),i)
  invFun
    | (.inl (.inl (j,r)),i) => .inl (.inl (j,i,r))
    | (.inl (.inr (j,r)),i) => .inl (.inr (j,i,r))
    | (.inr (j,r),i) => .inr (j,i,r)
  left_inv := by rintro ((x|x)|x) <;> rfl
  right_inv := by rintro ⟨(x|x)|x,i⟩ <;> rfl

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 500000 in
theorem split_mat (P : Layout B d g I K R) (Q : Layout B d g I K C)
    (a : Fin B → Letters I d g) :
    (fromBlocks (withPaths (P.operator a)) 0 0 (withPaths (Q.operator a))).submatrix
      (splitLevels B R C) (splitLevels B R C) = withPaths ((P.both Q).operator a) := by
  have hz (j k) : (Link.blank : Link B I d g).atAddr a j k = 0 := rfl
  ext ((⟨j,r|c⟩|⟨j,r|c⟩)|⟨j,r|c⟩) ((⟨k,s|t⟩|⟨k,s|t⟩)|⟨k,s|t⟩) <;>
    simp [withPaths,splitLevels,operator,both,bothWire,Matrix.one_apply,hz]

theorem pile_mat (P : J → Layout B d g I K R) (a : Fin B → Letters I d g) :
    (blockDiagonal (fun i => withPaths ((P i).operator a))).submatrix
      (splitPile B J R) (splitPile B J R) = withPaths ((repeatOn P).operator a) := by
  ext ((⟨j,i,r⟩|⟨j,i,r⟩)|⟨j,i,r⟩) ((⟨k,l,s⟩|⟨k,l,s⟩)|⟨k,l,s⟩) <;>
    by_cases he : i = l <;>
    simp [withPaths,blockDiagonal_apply,splitPile,operator,repeatOn,repeatWire,Matrix.one_apply,
      he,Link.atAddr,Link.blank]

theorem Excites.both {P : Layout B d g I K R} {Q : Layout B d g I K C}
    {a : Fin B → Letters I d g} {p q f y}
    (h : P.Excites a p f) (l : Q.Excites a q y) : (P.both Q).Excites a (p*q) (f+y) := by
  have hh := (Performs.both h l).pull (splitLevels B R C)
  rw [split_mat] at hh
  unfold Excites
  refine Eq.mp (congrArg (fun Z => Performs _ Z _ _) ?_) hh
  ext ((⟨j,r|c⟩|⟨j,r|c⟩)|⟨j,r|c⟩) k <;> rfl

theorem Excites.repeatOn {P : J → Layout B d g I K R}
    {a : Fin B → Letters I d g} {p : J → ℝ → ℝ} {f : J → ℝ → K → ℝ}
    (h : ∀ i, (P i).Excites a (p i) (f i)) :
    (Layout.repeatOn P).Excites a (∏ i, p i) (∑ i, f i) := by
  have hh := (Performs.pile h).pull (splitPile B J R)
  rw [pile_mat] at hh
  unfold Excites
  refine Eq.mp (congrArg (fun Z => Performs _ Z _ _) ?_) hh
  ext ((x|x)|x) k <;> rfl

end Layout

end Cells
end ConnectedDS
