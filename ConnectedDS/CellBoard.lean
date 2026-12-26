module

public import ConnectedDS.AddressTransfer
public import ConnectedDS.Mix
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
variable {B : ℕ} {R K L D : Type}

abbrev Address (B : ℕ) := Fin B
abbrev Position (B : ℕ) (R : Type) := Fin B × R

@[expose] def EdgeStep (z : Fin B → Fin B → ℝ) : Prop :=
  ∃ a b : Bool, ∀ j k, z j k ≠ 0 → j.val + a.toNat = k.val + b.toNat

@[expose] def endAt (e : Bool) (j : Fin B) : Prop :=
  if e then j.val+1 = B else j.val = 0

@[expose] def UniformEnds {I : Type} (f : Fin B → I) : Prop :=
  ∀ j k : Fin B, (∀ e, endAt e j ↔ endAt e k) → f j = f k

/-- Binary coordinates of the admissible local permutations. The last condition
says their affine equations suffice on the Boolean cube. -/
structure Alphabet (L D : Type) where
  flag : D → L → ℝ
  binary : ∀ d l, Binary (flag d l)
  integral : ∀ F : (L → ℝ) →ₗ[ℝ] ℝ, F 1 = 1 →
    (∀ d, Binary (F (flag d))) → ∃ l, ∀ d, F (flag d) = flag d l

structure Board (B : ℕ) (R K L D : Type) extends Alphabet L D where
  many : 2 ≤ B
  mobile : R → R → Bool
  const : R → R → Fin B → Fin B → ℝ
  value : R → R → L → ℝ
  contact : R → Option (Fin B × K)
  ends : ∀ {r j i}, contact r = some (j,i) → ∃ e, endAt e j
  mob_sym : ∀ r s, mobile r s = mobile s r
  const_sym : ∀ r s j k, const r s j k = const s r k j
  val_sym : ∀ r s l, value r s l = value s r l
  mob_diag : ∀ r, mobile r r = false
  const_diag : ∀ r j, const r r j j = 0
  fx : ∀ r s j k, SignValue (const r s j k)
  va : ∀ r s l, SignValue (value r s l)
  step : ∀ r s, EdgeStep (const r s)
  steady : ∀ r s (F : ℝ → ℝ), F 0 = 0 →
    UniformEnds (fun j => ∑ k, F (const r s j k))
  positive : ∀ r s, mobile r s = true → ∃ d, ∀ l, flag d l = ind (value r s l = 1)
  negative : ∀ r s, mobile r s = true → ∃ d, ∀ l, flag d l = ind (value r s l = -1)
  perm : L → Equiv.Perm R
  coord : ∀ r s, ∃ d, ∀ l, flag d l = delta (perm l r) s
  pattern : R → R → Axis → ℝ
  pattern_eq : ∀ r s l i, (if mobile r s then amplitude (value r s l) i else 0) =
    pattern (perm l r) (perm l s) i

namespace Board
variable (T : Board B R K L D) (a : Fin B → L)

@[expose] def signed (x y : Position B R) :=
  if T.mobile x.2 y.2 then delta x.1 y.1 * T.value x.2 y.2 (a x.1)
  else T.const x.2 y.2 x.1 y.1

@[expose] def cell (x y : Position B R) (p q : Label) :=
  if T.mobile x.2 y.2 then delta x.1 y.1 * block true (T.value x.2 y.2 (a x.1)) p q
  else block false (T.const x.2 y.2 x.1 y.1) p q

theorem cell_binary (x y : Position B R) (p q : Label) :
    Binary (T.cell a x y p q) := by
  rw [cell]; split
  · rcases delta_binary x.1 y.1 with e|e
    · simp [e,Binary]
    · rw [e,one_mul];exact block_binary _ (T.va _ _ _) _ _
  · exact block_binary _ (T.fx _ _ _ _) _ _

theorem cell_diag (x : Position B R) (p q : Label) : T.cell a x x p q = 0 := by
  simp [cell,T.mob_diag,T.const_diag,block_absent]

theorem cell_symm (x y : Position B R) (p q : Label) :
    T.cell a x y p q = T.cell a y x q p := by
  rw [cell,cell,T.mob_sym x.2,T.const_sym x.2,T.val_sym x.2]
  by_cases he : x.1 = y.1
  · rw [he,block_symm,block_symm false]
  · simp [delta,he,Ne.symm he,block_symm false _ p q]

theorem cell_dot (x y : Position B R) (p : Label) :
    T.cell a x y p ⬝ᵥ spin = 4*T.signed a x y * spin p := by
  unfold cell signed
  split
  · change (delta x.1 y.1 • block _ _ p) ⬝ᵥ spin = _
    rw [smul_dotProduct,block_spin,smul_eq_mul];ring
  · exact block_spin _ _ _

end Board

end Cells
end ConnectedDS
