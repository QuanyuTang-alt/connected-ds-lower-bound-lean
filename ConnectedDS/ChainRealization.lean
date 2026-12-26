module

public import ConnectedDS.ChainEntry
public import ConnectedDS.Transfer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Filter Polynomial
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Scheme
open Fixed Links QuaternionWord PathPoly
variable {S : Scheme}

abbrev pairs (S : Scheme) := S.B*(S.d*2^S.j)
abbrev ChainRows (S : Scheme) := Fin S.pairs × Side
abbrev ChainCols (S : Scheme) := (Fin S.B × Rectangle.Cols S.d (2^S.j) LinkCol) ⊕
  (Fixed.Slot S.pairs × Index)

@[expose] def chainRect (S : Scheme) (h : 1024 ≤ S.g) (u : S.Lists) :
    Matrix S.ChainRows S.ChainCols ℝ :=
  fromCols ((S.chainArray h).packed u) (Fixed.chainFixed S.pairs)

theorem chainRect_sign (h : 1024 ≤ S.g) (u : S.Lists) (i : S.ChainRows) (j : S.ChainCols) :
    SignValue (S.chainRect h u i j) := by
  cases j with
  | inl a =>
    simp only [chainRect,fromCols_apply_inl, Rectangle.packed,submatrix_apply]
    exact stacked_signed (fun _ _ _ => (S.chainArray h).array_signed _ _) _ _
  | inr b => exact Fixed.chain_signed _ _

theorem chainRect_gram (h : 1024 ≤ S.g) (u : S.Lists) :
    let A := S.chainRect h u
    A * Aᵀ = (chain (Word.symbol u)).adj.submatrix (unroll S.pairs) (unroll S.pairs) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp only [chainRect,gram_append,Matrix.add_apply,Rectangle.packed_gram,Fixed.chain_gram,
    submatrix_apply,chain_entry h]

theorem chain_card (S : Scheme) :
    Fintype.card S.ChainRows = 8*S.r ∧ Fintype.card S.ChainCols = 32*S.r := by
  rw [S.r_eq]
  simp [ChainRows,ChainCols,pairs,Side,LinkCol,Edge,Rectangle.Cols,Fixed.Slot,Index]
  constructor <;> ring

@[expose] def ends (S : Scheme) (u : S.Lists) (ν : Index) : S.ChainRows → ℝ :=
  (chain (Word.symbol u)).ends ν 0 ∘ unroll S.pairs

@[expose] def endValue (j r : ℕ) (z : ℤ) (t : ℝ) :=
  2 * (ev t (P j r) / ev t (Q j r)) +
  2 * ((ev t T ^ (2*r-1) / ev t (Q j r)) * z)

theorem unrolledProfile {j r d b : ℕ} (u : Word (2^j) d b) (ν : Index)
    (hr : r = b*(d*2^j)) (hn : 0 < r) :
    let A := chain (Word.symbol u)
    Profile (gramPencil A.adj) (A.ends ν 0) (Q j r ^ 4)
      (endValue j r (product u ν 0)) := by
  subst r
  filter_upwards [QuaternionWord.response u ν hn] with t ht
  rw [map_pow]
  exact ht

theorem chainProfile (h : 1024 ≤ S.g) (u : S.Lists) (ν : Index) (hn : 0 < S.r) :
    Realized (S.chainRect h u) (S.ends u ν)
      (Q S.j S.r ^ 4 * U^(24*S.r)) (endValue S.j S.r (product u ν 0)) := by
  obtain ⟨ha,hb⟩ := S.chain_card
  have hc : Fintype.card S.ChainCols = Fintype.card S.ChainRows + 24*S.r := by omega
  exact Profile.transfer (A := S.chainRect h u) (q := Q S.j S.r ^ 4 * U^(24*S.r))
    ((unrolledProfile u ν S.r_eq hn).pull (unroll S.pairs)) (chainRect_gram h u) hc rfl

end Scheme
end ConnectedDS
