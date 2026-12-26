module

public import ConnectedDS.TrackLink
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

abbrev baseLetter : Letters I d g := fun _ _ => Equiv.refl _

structure Layout (B d g : ℕ) (I K R : Type) where
  addr : R → Option (Fin B × K)
  endpoint : ∀ {r j k}, addr r = some (j,k) → ∃ e, endAt e j
  wire : R → R → Link B I d g
  diag : ∀ r, wire r r = Link.blank
  symm : ∀ r s, wire r s = (wire s r).rev
  perm : Letters I d g → Equiv.Perm R
  coord : ∀ r s, Named (fun l => delta (perm l r) s)
  modes : ∀ r s l i, (wire r s).mode l i = (wire (perm l r) (perm l s)).mode baseLetter i

namespace Layout
variable (P : Layout B d g I K R)

@[expose] def board (hb : 2 ≤ B) : Board B R K (Letters I d g) (Flags I d g) where
  toAlphabet := alphabet I d g
  many := hb
  mobile r s := (P.wire r s).mob
  const r s := (P.wire r s).fix
  value r s := (P.wire r s).val
  contact := P.addr
  ends := P.endpoint
  mob_sym r s := by rw [P.symm r s];rfl
  const_sym r s j k := by rw [P.symm r s];rfl
  val_sym r s l := by rw [P.symm r s];rfl
  mob_diag r := by rw [P.diag];rfl
  const_diag r j := by rw [P.diag];rfl
  fx r s := (P.wire r s).fx
  va r s := (P.wire r s).va
  step r s := (P.wire r s).step
  steady r s := (P.wire r s).rows
  positive r s _ := (P.wire r s).signs 1 one_ne_zero
  negative r s _ := (P.wire r s).signs (-1) (by norm_num)
  perm := P.perm
  coord := P.coord
  pattern r s := (P.wire r s).mode baseLetter
  pattern_eq := P.modes

@[expose] def operator (a : Fin B → Letters I d g) :
    Matrix (Position B R) (Position B R) ℝ :=
  Matrix.of fun x y => 4 * (P.wire x.2 y.2).atAddr a x.1 y.1

@[expose] def port : Matrix (Position B R) K ℝ :=
  Matrix.of fun x k => ind (P.addr x.2 = some (x.1,k))

structure Rect (B d g : ℕ) (I K R C : Type) where
  addr : R → Option (Fin B × K)
  endpoint : ∀ {r j k}, addr r = some (j,k) → ∃ e, endAt e j
  entry : R → C → Link B I d g
  perm : Letters I d g → Equiv.Perm R
  coord : ∀ r s, Named (fun l => delta (perm l r) s)
  modes : ∀ r c l i, (entry r c).mode l i = (entry (perm l r) c).mode baseLetter i

namespace Rect
variable (A : Rect B d g I K R C)

@[expose] def cross : R ⊕ C → R ⊕ C → Link B I d g
  | .inl r,.inr c => A.entry r c
  | .inr c,.inl r => (A.entry r c).rev
  | .inl _,.inl _ => .blank
  | .inr _,.inr _ => .blank

@[expose] def layout : Layout B d g I K (R ⊕ C) where
  addr := Sum.elim A.addr (fun _ => none)
  endpoint := by
    rintro (r|c) j k h
    · exact A.endpoint h
    · cases h
  wire := A.cross
  diag := by rintro (r|c) <;> rfl
  symm := by rintro (r|c) (s|t) <;> rfl
  perm l := Equiv.sumCongr (A.perm l) (Equiv.refl _)
  coord := by
    rintro (r|c) (s|t)
    · obtain ⟨q,hq⟩ := A.coord r s
      refine ⟨q,fun l => ?_⟩
      by_cases h : A.perm l r = s <;> simp [delta,hq,h]
    · simp [delta];exact named_zero
    · simp [delta];exact named_zero
    · exact named_delta (.inr c : R ⊕ C) (.inr t)
  modes := by
    rintro (r|c) (s|t) l i
    · rfl
    · exact A.modes r t l i
    · exact A.modes s c l i
    · rfl
end Rect
end Layout

end Cells
end ConnectedDS
