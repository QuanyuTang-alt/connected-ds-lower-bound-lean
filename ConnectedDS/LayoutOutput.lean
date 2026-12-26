module

public import ConnectedDS.LayoutSum
public import ConnectedDS.Performance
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

variable [Fintype R] [DecidableEq K]

@[expose] def Excites [DecidableEq R] (P : Layout B d g I K R) (a : Fin B → Letters I d g)
    (p : ℝ → ℝ) (f : ℝ → K → ℝ) :=
  Performs (withPaths (P.operator a)) (tripleZero (((4:ℝ)⁻¹) • P.port)) p f

@[expose] def triple {V W : Type} (e : V ≃ W) : WithPaths V ≃ WithPaths W :=
  Equiv.sumCongr (Equiv.sumCongr e e) e

theorem tower_pull {V W : Type} [DecidableEq V] [DecidableEq W]
    (A : Matrix W W ℝ) (e : V ≃ W) :
    (withPaths A).submatrix (triple e) (triple e) = withPaths (A.submatrix e e) := by
  ext ((i|i)|i) ((j|j)|j) <;> simp [withPaths,triple,Matrix.one_apply]

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

@[expose] def rowCol (e : Position B R ≃ V) (l : Position B C ≃ W) :
    Position B (R ⊕ C) ≃ V ⊕ W where
  toFun
    | (j,.inl r) => .inl (e (j,r))
    | (j,.inr c) => .inr (l (j,c))
  invFun
    | .inl y => ((e.symm y).1,.inl (e.symm y).2)
    | .inr y => ((l.symm y).1,.inr (l.symm y).2)
  left_inv := by rintro ⟨j,r|c⟩ <;> simp
  right_inv := by rintro (v|w) <;> simp

namespace Rect
variable (P : Rect B d g I K R C) (a : Fin B → Letters I d g)
  (e : Position B R ≃ V) (l : Position B C ≃ W)

omit [Fintype R] [DecidableEq K] [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W] in
theorem matrix_eq {A : Matrix V W ℝ}
    (hm : ∀ x : Position B R, ∀ y : Position B C,
      (P.entry x.2 y.2).atAddr a x.1 y.1 = A (e x) (l y)) :
    ((4:ℝ) • signedBlock A).submatrix (rowCol e l) (rowCol e l) = P.layout.operator a := by
  ext ⟨j,r|c⟩ ⟨k,s|t⟩
  · simp [signedBlock,rowCol,operator,layout,cross,Link.atAddr,Link.blank]
  · exact congrArg ((4:ℝ) * ·) (hm (j,r) (k,t)).symm
  · change 4 * A (e (k,s)) (l (j,c)) = 4 * (P.entry s c).rev.atAddr a j k
    rw [Link.rev_at,← hm (k,s) (j,c)]
  · simp [signedBlock,rowCol,operator,layout,cross,Link.atAddr,Link.blank]

omit [Fintype R] [DecidableEq K] [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W] in
theorem hit_eq {x : V → ℝ} {o : Option K}
    (hc : ∀ y : Position B R, ∀ k, ind (P.addr y.2 = some (y.1,k)) = x (e y) * ind (o = some k)) :
    (hit (levelZero (Sum.elim x (0 : W → ℝ))) o).submatrix (triple (rowCol e l)) id =
      tripleZero (((4:ℝ)⁻¹) • P.layout.port) := by
  ext ((⟨j,r|c⟩|i)|i) k
  · change (4:ℝ)⁻¹ * x (e (j,r)) * ind (o = some k) =
      (4:ℝ)⁻¹ * ind (P.addr r = some (j,k))
    rw [mul_assoc,hc (j,r)]
  all_goals simp [hit,levelZero,triple,tripleZero,rowCol,port,layout]

theorem excites [Fintype C] [DecidableEq R] [DecidableEq C] {A : Matrix V W ℝ} {x : V → ℝ} {o : Option K} {p f}
    (hr : Realized A x p f)
    (hm : ∀ y : Position B R, ∀ z : Position B C, (P.entry y.2 z.2).atAddr a y.1 z.1 = A (e y) (l z))
    (hc : ∀ y : Position B R, ∀ k, ind (P.addr y.2 = some (y.1,k)) = x (e y) * ind (o = some k)) :
    P.layout.Excites a (fun t => ev t p) (fun t k => gain A x t * ind (o = some k)) := by
  have hh := (hit_performs hr o).pull (triple (rowCol e l))
  rw [signedLevels,tower_pull,P.matrix_eq a e l hm,P.hit_eq e l hc] at hh
  exact hh
end Rect

end Layout

end Cells
end ConnectedDS
