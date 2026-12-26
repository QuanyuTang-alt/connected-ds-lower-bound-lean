module

public import ConnectedDS.CellSignal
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

abbrev Mode := Bool ⊕ Bool

@[expose] def tally : Mode → Fin B → ℕ
  | .inl b,j => j.val + b.toNat
  | .inr false,j => j.val - 1
  | .inr true,j => B - j.val - 2

theorem tally_le (m : Mode) (j : Fin B) : tally m j ≤ B := by
  rcases m with (_|_)|(_|_) <;> simp [tally] <;> omega

@[expose] def stamp (t : Kind R) (m : Mode) (k : ℕ) :=
  tag (role (B := B) t) (fun x => tally m x.1) k

abbrev Code (R D : Type) (d : ℕ) :=
  Kind R ⊕ (Zone × Kind R) ⊕ (Kind R × Mode × Fin d) ⊕
  (Zone × R × Label × Label) ⊕ (Axis × D) ⊕ (Axis × D × R) ⊕ (D × D × Bool)

namespace Board
variable (T : Board B R K L D) (a : Fin B → L)

@[expose] def bitval (i : D) (j : Fin B) := T.flag i (a j)
@[expose] def joint (i h : D) (b : Bool) (j : Fin B) :=
  if b then parity (T.bitval a i j) (T.bitval a h j) else T.bitval a i j * T.bitval a h j

theorem bitval_binary (i : D) (j : Fin B) : Binary (T.bitval a i j) := T.binary _ _
theorem joint_binary (i h : D) (b : Bool) (j : Fin B) : Binary (T.joint a i h b j) := by
  rw [joint]; split
  · exact (T.bitval_binary a i j).parity (T.bitval_binary a h j)
  · exact (T.bitval_binary a i j).mul (T.bitval_binary a h j)

@[expose] def ink (d : ℕ) : Code R D d → Site B R → ℝ
  | .inl t => role t
  | .inr (.inl (e,t)) => zone e t
  | .inr (.inr (.inl (t,m,k))) => stamp t m k.val
  | .inr (.inr (.inr (.inl (e,r,p,n)))) => if Opp p n then slice e r (pair p n) else 0
  | .inr (.inr (.inr (.inr (.inl (i,h))))) => chooseSide i (T.bitval a h)
  | .inr (.inr (.inr (.inr (.inr (.inl (i,h,r)))))) => halfChoice i (T.bitval a h) r
  | .inr (.inr (.inr (.inr (.inr (.inr (h,l,b)))))) => chooseSide 0 (T.joint a h l b)

theorem ink_binary (c : Code R D d) (v : Site B R) : Binary (T.ink a d c v) := by
  rcases c with t|⟨e,t⟩|⟨t,m,k⟩|⟨e,r,p,n⟩|⟨i,h⟩|⟨i,h,r⟩|⟨h,l,b⟩
  · exact role_binary _ _
  · exact zone_binary _ _ _
  · exact (role_binary t v).mul (ind_binary _)
  · rw [ink];split
    · rename_i ho
      exact sheet_binary (fun _ q => (delta_binary _ _).mul (pair_binary ho q)) _ _
    · exact Or.inl rfl
  · exact choose_binary (T.bitval_binary a h) i v
  · exact halfChoice_binary (T.bitval_binary a h) i r v
  · exact choose_binary (T.joint_binary a h l b) 0 v

@[expose] def aux (d : ℕ) (c : Code R D d) : Set (Site B R) := {v | T.ink a d c v = 1}

end Board

end Cells
end ConnectedDS
