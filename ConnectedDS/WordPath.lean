module

public import ConnectedDS.Coding
public import ConnectedDS.DecodePath
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Polynomial
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Word
open Affine PathPoly
variable {g d B p : ℕ} [Fact p.Prime]

/-- A fixed initial slot followed by the d permutations. Singleton
columns at the two ends supply the missing incident edge there. -/
@[expose] def slot (u : Word g d B) (b : Fin B) : Fin (d*g+1) → ℤ :=
  Fin.cases 2 (fun i =>
    let x := finProdFinEquiv.symm i
    3 + (u b x.1 x.2).val)

@[expose] def entry (u : Word g d B) (i : Fin (B * (d*g+1))) : ℤ :=
  let x := finProdFinEquiv.symm i
  slot u x.1 x.2

@[expose] def rows (u : Word g d B) := List.ofFn (entry u)

@[simp] theorem length_rows (u : Word g d B) : (rows u).length = B * (d*g+1) :=
  List.length_ofFn

theorem entry_bounds (u : Word g d B) (i) : 2 ≤ entry u i ∧ entry u i ≤ (g : ℤ) + 2 := by
  have h (b : Fin B) (j : Fin (d*g+1)) : 2 ≤ slot u b j ∧ slot u b j ≤ (g : ℤ) + 2 := by
    cases j using Fin.cases with
    | zero => simp [slot]
    | succ t =>
      simp only [slot,Fin.cases_succ]
      omega
  exact h _ _

theorem row_bounds (u : Word g d B) {a : ℤ} (ha : a ∈ rows u) :
    2 ≤ a ∧ a ≤ (g : ℤ) + 2 := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  exact entry_bounds u i

theorem recover_residues {s t : Word g d B} (hg : g ≤ p)
    (h : (rows s).map (Int.castRingHom (ZMod p)) = (rows t).map (Int.castRingHom (ZMod p))) :
    s = t := by
  rw [rows,rows,List.map_ofFn,List.map_ofFn,List.ofFn_inj] at h
  funext b l
  apply Equiv.ext
  intro i
  have hh := congrFun h (finProdFinEquiv (b,(finProdFinEquiv (l,i)).succ))
  simp only [Function.comp_apply,entry,Equiv.symm_apply_apply,slot,Fin.cases_succ] at hh
  simp at hh
  apply Fin.ext
  exact (ZMod.val_natCast_of_lt ((s b l i).isLt.trans_le hg)).symm.trans
    ((congrArg ZMod.val hh).trans (ZMod.val_natCast_of_lt ((t b l i).isLt.trans_le hg)))

theorem decode_rows (hp : 16 < p) (hg : g ≤ p) :
    Function.Injective (fun u : Word g d B =>
      (red p (K (rows u)),red p (K (rows u).tail))) := by
  intro s t h
  obtain ⟨ha,hb⟩ := Prod.mk.inj h
  apply recover_residues hg
  refine decode hp (by simp) ha ?_
  have hl : (rows s).length = (rows t).length := by simp
  cases h₁ : rows s <;> cases h₂ : rows t <;>
    simp [h₁,h₂] at hl hb ⊢
  exact hb

end Word
end ConnectedDS
